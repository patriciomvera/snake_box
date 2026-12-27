import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s28168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 1062968266563846232) (lf 57349)) (node (lf 90068884478223274941366282) (lf 981902372551442456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 9298140911126400680014) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 891789696731381772) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 918829992434565166) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 8855419025868775440412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 105013293023252) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 8707709960891962720276) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10182728842672787832836) (lf 783705503087034384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 8855274920576303972398) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1098983323848310826) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 115455700910116) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 9150666003643397701648) (lf 121508719730829) (lf 121508719730829)) (node (lf 1679437) (lf 1135009369000935482) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 990907373118521426) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277117) (lf 1062960569982206008) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 963856087935975452) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 9298140915524447191126) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8117450174931155845132) (lf 2039929) (lf 2039929))) (node (node (lf 918813498284261508) (lf 981886984287633466) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124558541550665754) (lf 918834384642424876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 1062930883168428052) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664395965) (lf 8117540251321749930004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429905047) (lf 9150368766067990708240) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 9150666020136072118318) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 120959097602104) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 6936777505910978658346) (lf 3277077) (lf 3277077))) (node (node (lf 516111) (lf 112155286667288) (lf 516111) (lf 516111)) (node (lf 7315496973) (lf 8043708263219759530048) (lf 7315496973) (lf 7315496973)) (node (lf 7449731119) (lf 1062970465587028060) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 7969876248729490063420) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 89619862028304) (lf 10000375941) (lf 10000375941)) (node (lf 12953444497) (lf 837755298235498524) (lf 12953444497) (lf 12953444497)) (node (lf 1761367) (lf 129755190755423) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 9003074034455920082956) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11745222791) (lf 131948912214051) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026797) (lf 1116998268757737516) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832738461) (lf 115455096930340) (lf 14832738461) (lf 14832738461)) (node (lf 974943) (lf 945849385739436068) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 7527136352371890192400) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 9150503894947532996662) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032805) (lf 945863686705791044) (lf 8121032805) (lf 8121032805)) (node (lf 3408159) (lf 8707755008982864412714) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 100061195714584) (lf 2214797329) (lf 2214797329)) (node (lf 1062962225558880396) (lf 9150666030031676768320) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 8707529812508821061644) (lf 16175194349) (lf 16175194349)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2885787659) (lf 918823944650850332) (lf 2885787659) (lf 2885787659)) (node (lf 16308986035) (lf 8855355975473992138780) (lf 16308986035) (lf 16308986035)) (node (lf 1108004270019068054) (lf 945832893937762316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846315739) (lf 765693307493105684) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422740499) (lf 79170474541072) (lf 3422740499) (lf 3422740499)) (node (lf 16980091067) (lf 136347495596076) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 108864469516326) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 134148203675684) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 7896134284241535614992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99739700883462732043010058) (lf 7527136375461634375738) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 108864469794886) (lf 16846250155) (lf 16846250155)) (node (lf 3457325) (lf 891820483057057848) (lf 3457325) (lf 3457325))) (node (node (lf 1315106069726666786) (lf 963882476215304216) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7583948877) (lf 8855419052257054507084) (lf 7583948877) (lf 7583948877)) (node (lf 16846315699) (lf 972854491231862796) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 1062957271447568452) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 837765199679471754) (lf 1080983764853276696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981902380672499858) (lf 981902372551442516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 990868890009927692) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 963865988708352046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252682399894) (lf 9298239962830412316700) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608357357895706) (lf 891817739512496148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 8117450179329202356244) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312389) (lf 927820693310373904) (lf 10537312389) (lf 10537312389)) (node (lf 11806492703664705601568) (lf 918829987132964910) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 909832140035276850) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 129749620686884) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 783712100156669976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5167996941) (lf 9150666026733141884986) (lf 5167996941) (lf 5167996941)) (node (lf 132507057823949) (lf 1098993770618060882) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440961) (lf 1098993765584617528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1134992876326191132) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 9298239996915272777818) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077785) (lf 891789699013197836) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 963875884313002048) (lf 1171471) (lf 1171471)) (node (lf 138001394393267) (lf 1116992771199516716) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 105014769303588) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 9003001981259928535060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428900450345598996) (lf 7600878292670588829712) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125907840311429) (lf 837769591886659638) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 129749620613176) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 93465468141610) (lf 3408153) (lf 3408153))) (node (node (lf 1319055) (lf 136347495268376) (lf 1319055) (lf 1319055)) (node (lf 121509793849541) (lf 963875879145603136) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 129749620686943) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 8707755018878469062716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617368583) (lf 95668450738200) (lf 2617368583) (lf 2617368583)) (node (lf 1974417) (lf 7527136358968959959068) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215052822) (lf 105012756004876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200477912) (lf 882786895388770324) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1187857) (lf 1080983764853276739) (lf 1187857) (lf 1187857)) (node (lf 68723570860077) (lf 963882476215304236) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 120952655151140) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 1098971775351734308) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 8043645186436697161744) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 9298086854736732602422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 990899682979577924) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 9003074050948594499626) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 918836583665713176) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 8855365009061525962828) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 801717702841630732) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 7969939303522319876164) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10403029131) (lf 1134996726765027356) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 7896134290838605381660) (lf 16443138197) (lf 16443138197)) (node (lf 5973401685) (lf 990868890211549196) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 882786895388934164) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1116971880478343184) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472861) (lf 1117010363385823276) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 120959097602086) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 103361072824356) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 963849490866536464) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416455883) (lf 8855301948771138011194) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930661) (lf 945866978798223434) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 990899676335603768) (lf 3162419) (lf 3162419))) (node (node (lf 30239724199943) (lf 1135019264605519896) (lf 30239724199943) (lf 30239724199943)) (node (lf 925773) (lf 9298276018015710412876) (lf 925773) (lf 925773)) (node (lf 68727597867093) (lf 7231889365801174908940) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309923) (lf 972886378143219782) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 1135043453861691416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076883) (lf 1080983764853276756) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130775) (lf 7231970430594467725324) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720907) (lf 1135002774548742190) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524816023577) (lf 918829986595848236) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 945837291984273428) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 891794097059708948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 1116971880478507024) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231151776) (lf 927837186387722286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 105015306682418) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 1062942977795899430) (lf 3260685) (lf 3260685))) (node (node (lf 270351) (lf 927827290380009496) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 918839882737614912) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 118754235899992) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 1098997064119550008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 7084369465202851627036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 105013293342740) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943320) (lf 8117540246923703418892) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154239495) (lf 1116998271643877440) (lf 3154239495) (lf 3154239495)) (node (lf 138001260109995) (lf 1080966172666970156) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 103360468844580) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056891) (lf 93461307244580) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 9150404794865009737744) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 7600923349557583544374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 990895278490615868) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 7969840210036866383914) (lf 3522841) (lf 3522841))) (node (node (lf 1564827) (lf 927837185984806936) (lf 1564827) (lf 1564827)) (node (lf 121509793849485) (lf 1135012667535818816) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 1099008059235991647) (lf 16040911023) (lf 16040911023)) (node (lf 3260753) (lf 972880880585080892) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1237127) (lf 136350381572120) (lf 1237127) (lf 1237127)) (node (lf 11289668611578869858322) (lf 8043645193033766928412) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415303) (lf 860290892316508172) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615675) (lf 81370840072212) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187983) (lf 1135043456478969976) (lf 1187983) (lf 1187983)) (node (lf 68723839311901) (lf 113255335444524) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832836769) (lf 129749620613156) (lf 14832836769) (lf 14832836769)) (node (lf 2056431) (lf 1062947375842476068) (lf 2056431) (lf 2056431))) (node (node (lf 33537319477261) (lf 7600977371862391160848) (lf 33537319477261) (lf 33537319477261)) (node (lf 860231) (lf 1116992771199762486) (lf 860231) (lf 860231)) (node (lf 7181262891) (lf 1062957277017636932) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 8707746006181656166450) (lf 3326245) (lf 3326245))) (node (node (lf 1581217) (lf 105558753935384) (lf 1581217) (lf 1581217)) (node (lf 131405532717199) (lf 981896874993287244) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 891789696731217932) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 9002956971651933814852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624270987) (lf 102265520603180) (lf 13624270987) (lf 13624270987)) (node (lf 134153036513428) (lf 981870486714220572) (lf 134153036513428) (lf 134153036513428)) (node (lf 5973401625) (lf 1062926485121916940) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 972858889278521364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 7084252365015470014480) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 1135026961187029036) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 860290894329774122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 972885277557686308) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 1134986279256752144) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410282221707) (lf 918836584202731578) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792429613) (lf 111063493050442) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326259) (lf 972886377069330488) (lf 3326259) (lf 3326259))) (node (node (lf 10847144912193109418018) (lf 1080977167783411736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1513271052682756112) (lf 1117005965339295822) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104933028083) (lf 8707628891700623392780) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244397) (lf 8117540285406610391122) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 864776894657429532) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 1135039055815114836) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 8707709956493916209164) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 864793393975787578) (lf 112710479126669) (lf 112710479126669)) (node (lf 33539064487979) (lf 1080959575597105196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020867820241098) (lf 990873288258060308) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224653501) (lf 8117513229723985657876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159251) (lf 7600842263873569800208) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 1116988373153251374) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 107764957872184) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 891820483057057830) (lf 3440913) (lf 3440913))) (node (node (lf 516123) (lf 95660598984728) (lf 516123) (lf 516123)) (node (lf 7315497029) (lf 9150503900445091135552) (lf 7315497029) (lf 7315497029)) (node (lf 1135039063399366860) (lf 1098997064119607384) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3293509) (lf 129749620686904) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 9150404801462079504412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 107764958093380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445145505848) (lf 990868890815528972) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745239183) (lf 1080976071694614604) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029082) (lf 105558753935404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 108858027065380) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 93462246801444) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 837748701165731856) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 9298023804341949300790) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 891820491177246788) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 7305793452179133595690) (lf 3473693) (lf 3473693))) (node (node (lf 855771900466610318) (lf 1135002771930857496) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 130305886822541) (lf 9298122889031309770816) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 6936642381429482881036) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227987) (lf 8707854098070271393852) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1187975) (lf 85766403620892) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 7600977378459460927516) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 891789698409218060) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 882786895388786708) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319057) (lf 837748699420622864) (lf 1319057) (lf 1319057)) (node (lf 11658900734477227884572) (lf 1117005965339246636) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 140752254075040) (lf 105015306240038) (lf 140752254075040) (lf 140752254075040)) (node (lf 1958079) (lf 118753161838628) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 8855355968876922372112) (lf 51131384569869) (lf 51131384569869)) (node (lf 860249) (lf 9150566945342316298294) (lf 860249) (lf 860249)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 990895278289027128) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 1116998268757737496) (lf 417827) (lf 417827)) (node (lf 130855776895118) (lf 8043744298613848326220) (lf 130855776895118) (lf 130855776895118)) (node (lf 16443662515) (lf 1098955282677268492) (lf 16443662515) (lf 16443662515)) (node (lf 3244381) (lf 9002983993249698086980) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7453250302387237781643) (lf 138549404860460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 81370236092436) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658419804) (lf 1098959680723943444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 7895909104260166680592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 7527091332868290822190) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 990896932791222314) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 1098986069003108388) (lf 2105585) (lf 2105585))) (node (node (lf 121506840682637) (lf 9298122862643030704144) (lf 121506840682637) (lf 121506840682637)) (node (lf 8043708269824413548682) (lf 9298077849736501100602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 1098989367538212938) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359035) (lf 1098987168514752568) (lf 3359035) (lf 3359035))) (node (node (lf 32438747504683) (lf 119852807913496) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 9150548944137946316878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582645) (lf 7969795157547918180364) (lf 16980582645) (lf 16980582645)) (node (lf 3375473) (lf 9003002015344788996178) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 9003074076237361938520) (lf 90117)) (node (lf 90068884532266470469812234) (lf 1080981565829988376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 9150666037728258162766) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 909804095509299212) (lf 8121147507) (lf 8121147507))) (node (node (lf 24740957888517) (lf 927837191689322542) (lf 24740957888517) (lf 24740957888517)) (node (lf 104465887019158) (lf 9150566931048665137180) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398278219) (lf 846758100181942292) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 7305793440084505690132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10182981044251920580612) (lf 819734300642869264) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11806208975238779568160) (lf 7527136368864564609070) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 1098971775352168490) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 118754235842596) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 9298239956233342550032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5167996997) (lf 8043744288718243676218) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873101) (lf 115461539561554) (lf 132507057873101) (lf 132507057873101)) (node (lf 3350935) (lf 972892974139195448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 981870486713892892) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 9298239994716249522262) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 882782499758440460) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918820095555379338) (lf 1080966176089964602) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 94905178124558541550600218) (lf 927841584031383596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1098983322371915796) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 8707836061681529323540) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963870385950048390) (lf 9297942718657935556624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 9298239972726016966702) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 120952655151160) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 846770192461004842) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 113254932512792) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458639373) (lf 8855365002464456196160) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 1098999268176199772) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 882808888037507132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 107212048072720) (lf 13221601413) (lf 13221601413)) (node (lf 16174817455) (lf 8855274910680699322396) (lf 16174817455) (lf 16174817455)) (node (lf 65426781003799) (lf 134153237332063) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754200477940) (lf 765693303332306964) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13892706439) (lf 131952334995540) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026781) (lf 1135012667535654956) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 118760074313764) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 972870983906312228) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 7600923328666862616592) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 9298077847537477845046) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 945863680263340100) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 945849387216158762) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 981884780365135896) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464460) (lf 9298276011418640646208) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248952557) (lf 9002677717688710758412) (lf 17248952557) (lf 17248952557)) (node (lf 3391829) (lf 891820485338775620) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033271307) (lf 927831143905607708) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 9150503880653881835548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270018969750) (lf 972882532268441612) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846315707) (lf 8707628896098669903892) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 963849490866044944) (lf 3422773267) (lf 3422773267)) (node (lf 139100906021021) (lf 138546787287084) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 111063492804646) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 882808885621522468) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663780156267462668) (lf 8855364976076177129488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291179273090748661770) (lf 7600923351756606799930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 108858631249990) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 909834881834975288) (lf 3359023) (lf 3359023))) (node (node (lf 10773348923200854310916) (lf 981896874993221656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 925775) (lf 9150566957436944203852) (lf 925775) (lf 925775)) (node (lf 16309182643) (lf 1062926485121449996) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 1098986069003403332) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548871) (lf 3309941) (lf 548871) (lf 548871)) (node (lf 1053944579064422562) (lf 1117012562409111576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089988771729391762) (lf 1080981565829988436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 76972793724940) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098442) (lf 981880387217866798) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737953558553) (lf 9298275991627431346204) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 909832138022010900) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 882786897804951572) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85771907383428) (lf 79170474704912) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 8855355985369596788782) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 972882534818578482) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 134148204068900) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 819740897712504856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132458688581) (lf 9298239979323086733370) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091597) (lf 1098993765584724050) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473729) (lf 990910671452045368) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 7527055294175667142684) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 9298276025712291807322) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077753) (lf 8707754992490189996044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 963877535526600768) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 1135007169977434156) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556749) (lf 105015306240036) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513899808129212) (lf 1062930883168501780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573015638421454868) (lf 819734302656217104) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125358017388738) (lf 8043618185729653817398) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547845) (lf 882810542942093372) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 1062942977796014122) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 138546786959384) (lf 1564833) (lf 1564833)) (node (lf 130305886871749) (lf 981890277923520576) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 134153237332072) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 909830485801779260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617434119) (lf 100066497314840) (lf 2617434119) (lf 2617434119)) (node (lf 16174817425) (lf 7600923335263932383260) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748167) (lf 860280996711710732) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200461528) (lf 945837291111481364) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1224996691971784716) (lf 1117012565295038554) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723570860061) (lf 1080976068271767596) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 12818645028) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 882803388063301668) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 8855301925681393827856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581701) (lf 963870381587464246) (lf 581701) (lf 581701)) (node (lf 7315742763) (lf 990899676537126980) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 972875381952938034) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 981886979388424216) (lf 1319069) (lf 1319069)) (node (lf 5302214727) (lf 9150512914241415659596) (lf 5302214727) (lf 5302214727)) (node (lf 7852679219) (lf 76969572335628) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 8117513256112264724548) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476770955) (lf 95668450738220) (lf 11476770955) (lf 11476770955)) (node (lf 16443220117) (lf 8043708243428550230044) (lf 16443220117) (lf 16443220117)) (node (lf 66526426882133) (lf 105012756545548) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 891794094777892884) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 1134986279256260624) (lf 12013707411) (lf 12013707411)) (node (lf 16980091037) (lf 1135024762163740716) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 12818645030) (lf 876611) (lf 876611)) (node (lf 17249050873) (lf 1062952873400696868) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 981863889644453904) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 9150449853951027707962) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 972888583004946506) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195187) (lf 107759119401016) (lf 3195187) (lf 3195187))) (node (node (lf 56628540203047) (lf 113255335444504) (lf 56628540203047) (lf 56628540203047)) (node (lf 630801) (lf 963883575726997582) (lf 630801) (lf 630801)) (node (lf 13724936103172250681444) (lf 7305676342096147333132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342691) (lf 1098987168515031110) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 783712100156801052) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369477) (lf 1117012562409111636) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 7453331359479384997900) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093899) (lf 864791194952532022) (lf 112710479093899) (lf 112710479093899)) (node (lf 1405189058732695606) (lf 95663149137964) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510733373595) (lf 972882532805312532) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 9002902902068126203924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 1134986279256424464) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 8855364992568851546158) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 97863514972210) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 118753161838630) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 963856087935844376) (lf 778273) (lf 778273)) (node (lf 51132458688525) (lf 7896125303430559924288) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 1062968272133914712) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178821) (lf 120953259130936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 7527091322972686172188) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 105015306608690) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 972854492306014220) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 1135012670153392192) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109979) (lf 1135009369000722476) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839492372788973043788) (lf 107764957872164) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1056887) (lf 103358119854116) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 9297978747454954586128) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 105015977771068) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 8117414162626811232298) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 95663149137944) (lf 1237135) (lf 1237135)) (node (lf 130305886871693) (lf 8043744292016778559552) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 666609713080860684) (lf 16040714415) (lf 16040714415)) (node (lf 3293521) (lf 8707836083671761879100) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1630343) (lf 138549404860440) (lf 1630343) (lf 1630343)) (node (lf 11289920815357227327522) (lf 8855301932278463594524) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441649815) (lf 882810539720867852) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255332443) (lf 1062930883167944724) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805715085) (lf 702640708586242064) (lf 10805715085) (lf 10805715085)) (node (lf 68723570745373) (lf 963883575726948396) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248755873) (lf 134153237332004) (lf 17248755873) (lf 17248755873)) (node (lf 2056383) (lf 103358120001572) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 918813494458548240) (lf 33537050976269) (lf 33537050976269)) (node (lf 729157) (lf 1135007169977679926) (lf 729157) (lf 729157)) (node (lf 16040960235) (lf 1062957271447494724) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 8707836078174203740210) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 963875879145439256) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 1080976068271833164) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 972854491231846412) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 8117540277710028996676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476885643) (lf 105564055535660) (lf 11476885643) (lf 11476885643)) (node (lf 16376021140) (lf 1080949679992766492) (lf 16376021140) (lf 16376021140)) (node (lf 66526426882073) (lf 1098983321835044876) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 990873288056438804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 7526974222785304559632) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1117024657037197356) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 990899676335603748) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638229) (lf 8043744265628499492880) (lf 103914654638229) (lf 103914654638229)) (node (lf 129207314800843) (lf 7896125300132025040954) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 111057654505546) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 990900775847247928) (lf 3424567) (lf 3424567))) (node (node (lf 10847144907794593103878) (lf 1117005965339246616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1135020364117213262) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 9002776796880513089548) (lf 16712114419) (lf 16712114419)) (node (lf 3309933) (lf 8707836095766389784658) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 918820090991181852) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 1135043453861691476) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 918836589504331834) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439015923739) (lf 1116988373152940076) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 105013293416468) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224522429) (lf 945837292588253204) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642899) (lf 783705505637187600) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 1135002771931168814) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 107758515421240) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 945863679390810150) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 100059182366744) (lf 778267) (lf 778267)) (node (lf 5167947789) (lf 9298077853035035983936) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 120959097700444) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 134148204068920) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 837759150552727568) (lf 1155205) (lf 1155205)) (node (lf 1581231) (lf 9297978754052024352796) (lf 1581231) (lf 1581231)) (node (lf 102762089264516544363790356) (lf 115461539487826) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955257345633878072) (lf 8707854071681992327180) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 1080976073842098252) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150619963546) (lf 963875879145439276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766861) (lf 111063492804644) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007727) (lf 846770192460890148) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 8855274904083629555728) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 918834385179476022) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 882798992432857130) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 864791188308672536) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629901) (lf 8855419045659984740416) (lf 130306960629901) (lf 130306960629901)) (node (lf 70926084186217) (lf 7231790286609372577804) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277139) (lf 1062952873401057340) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1187973) (lf 783715955829489692) (lf 1187973) (lf 1187973)) (node (lf 12282388627) (lf 918820091528314908) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 909832137485139980) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 945837291111497748) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 864770297587499024) (lf 1204243) (lf 1204243)) (node (lf 12953559227) (lf 1135020364117164076) (lf 12953559227) (lf 12953559227)) (node (lf 17181671584) (lf 12818251814) (lf 17181671584) (lf 17181671584)) (node (lf 1153058960071049406) (lf 120952453529636) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 85835946946058649289785356) (lf 9150503874056812068880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1477237858288320580) (lf 9298140897932261146678) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16040943819) (lf 945864779774967878) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 103361072824376) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 1135012667535654936) (lf 1400995) (lf 1400995)) (node (lf 130855776862350) (lf 8855401037858544992332) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880275) (lf 765688905285812236) (lf 16577880275) (lf 16577880275)) (node (lf 3277149) (lf 990899677141106756) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 8855401011470265925660) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 105013292875796) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 7231970434992514236436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 8043483056850111528976) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 819750795330633774) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 990885382885965866) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 108858631045156) (lf 2105537) (lf 2105537))) (node (node (lf 103914386137229) (lf 8855419019271705673744) (lf 103914386137229) (lf 103914386137229)) (node (lf 8634004080183119200394) (lf 8855364999165921312826) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630434348) (lf 972892981051457618) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391803) (lf 972888576092618808) (lf 3391803) (lf 3391803))) (node (node (lf 32438747488267) (lf 131948912214040) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 9298122896727891165262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114405) (lf 8707664920497642422284) (lf 16712114405) (lf 16712114405)) (node (lf 3408241) (lf 1098993765584797778) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 9003074078436385194076) (lf 155653)) (node (lf 102816082649227) (lf 1117010363385823256) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 9298239990318203011150) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 945832893065134092) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 95663149137955) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682399922) (lf 9298140883638609985564) (lf 135252682399922) (lf 135252682399922)) (node (lf 104576584825608357357961290) (lf 882810540257738772) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245805) (lf 7748515297854340235284) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981046450943836164) (lf 864770297587662864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705601592) (lf 864786791604420654) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1062968266563715108) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 9298275985030361579536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6241755211) (lf 8855419042361449857082) (lf 6241755211) (lf 6241755211)) (node (lf 139104127639757) (lf 115455701016658) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375425) (lf 990907372917112888) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 1080949679992438812) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076869) (lf 9298276023513268551766) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440393785) (lf 8707745985290935238668) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 918820095354028164) (lf 1135009371618508858) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916399648939) (lf 100061195714604) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 1098959680724262932) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 9002983966861419020308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338296188949) (lf 7084369458605781860368) (lf 31338296188949) (lf 31338296188949)) (node (lf 5704884293) (lf 9298276001523035996206) (lf 5704884293) (lf 5704884293)) (node (lf 6778560549) (lf 12818645048) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 882798990016839722) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 5637505048) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 9150512907644345892928) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 1098999263142862940) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 8707746011679214305340) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 89620666875928) (lf 13221666949) (lf 13221666949)) (node (lf 1581201) (lf 9150422815860589019164) (lf 1581201) (lf 1581201)) (node (lf 103366625961301253300994070) (lf 860268902083624972) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284696) (lf 81367618846740) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892968591) (lf 1080983764853276707) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311931) (lf 927853678659469356) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053652125) (lf 118753631862820) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 93465468026916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 864770298930003984) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 8855364996966898057270) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 972885284470063172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 8707836073776157229098) (lf 3522847) (lf 3522847))) (node (node (lf 4362346513) (lf 1080963973643681816) (lf 4362346513) (lf 4362346513)) (node (lf 8707854107422429315212) (lf 927853679062138956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663541484) (lf 76968364376076) (lf 140753663541484) (lf 140753663541484)) (node (lf 3424597) (lf 9002902928456405270596) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5033517067) (lf 981874339434151964) (lf 5033517067) (lf 5033517067)) (node (lf 12685041813) (lf 9298077833243826683932) (lf 12685041813) (lf 12685041813)) (node (lf 1108003719927611542) (lf 972854491702034444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846250203) (lf 9002776801278559600660) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 981863889643962384) (lf 5570453523) (lf 5570453523)) (node (lf 12953559197) (lf 981902372551442476) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 115461539381286) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 972880879511109668) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736230924) (lf 9150512881256066826256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233316286277107722) (lf 864793388674187322) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 1062958370959122502) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 945863679390810168) (lf 3408175) (lf 3408175))) (node (node (lf 1315106069256880132) (lf 1080976068271767576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 647185) (lf 9150666036628746534988) (lf 647185) (lf 647185)) (node (lf 9224480056519836713138) (lf 765688906225369100) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228003) (lf 9003074065242245660740) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155659) (lf 3342709) (lf 155659) (lf 155659)) (node (lf 1053937981793255562) (lf 1135026961187029016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970752647314) (lf 1117010363385823316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 1062926485121597452) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017453136196747268) (lf 1080959579020197934) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524816023607) (lf 819750793317302316) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 909808494965243924) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 8707745989688981749780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237015) (lf 981863889644126224) (lf 1237015) (lf 1237015)) (node (lf 12953559201) (lf 9150503890549486485550) (lf 12953559201) (lf 12953559201)) (node (lf 1990819) (lf 972875382422962226) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1099008059235991588) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615890572) (lf 864776894657298456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551710789) (lf 9298276008120105762874) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 990910678095855704) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506497) (lf 118754235842616) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 783712102706954268) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 9298276037806919712880) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305946681) (lf 8707773006888699510796) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 981890282822516800) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393259) (lf 864793387331960876) (lf 138001394393259) (lf 138001394393259)) (node (lf 51132995575837) (lf 12818251812) (lf 51132995575837) (lf 51132995575837)) (node (lf 9335178535360133824700) (lf 1098959680724336660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 84628054252200188107210772) (lf 8043600150440423374864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 112163408068740) (lf 8855274924974350483510) (lf 112163408068740) (lf 112163408068740)) (node (lf 134156258156740) (lf 882808887433527356) (lf 134156258156740) (lf 134156258156740)) (node (lf 3473689) (lf 7231970447087142141994) (lf 3473689) (lf 3473689))) (node (node (lf 1269911) (lf 864786790262095896) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 1080969471202066496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 134148204068959) (lf 16040943791) (lf 16040943791)) (node (lf 3178833) (lf 7969939299124273365052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 105564055535640) (lf 4765048839) (lf 4765048839)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415315) (lf 860285394758287372) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 972858889278357524) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 1135026963804553306) (lf 9731956877) (lf 9731956877)) (node (lf 35738221912093) (lf 1117004865827602476) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 6980100132) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 972875381952888868) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 9150449830861283524624) (lf 1286173) (lf 1286173)) (node (lf 7047012421) (lf 981884780365381686) (lf 7047012421) (lf 7047012421)) (node (lf 7449960491) (lf 107764958167108) (lf 7449960491) (lf 7449960491)) (node (lf 3260709) (lf 8707709977384637136946) (lf 3260709) (lf 3260709))) (node (node (lf 12953329809) (lf 918839882200645656) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 9298086866831360507980) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 846753699786424332) (lf 7986896947) (lf 7986896947)) (node (lf 3424599) (lf 945863680867319876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624254603) (lf 100066497314860) (lf 13624254603) (lf 13624254603)) (node (lf 12617924756) (lf 8855364982673246896156) (lf 12617924756) (lf 12617924756)) (node (lf 48934106603545) (lf 76972794044428) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 909808493555810324) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 702640709660016656) (lf 14161191059) (lf 14161191059)) (node (lf 1135012671898730652) (lf 1080983764853276716) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942147) (lf 129755190755366) (lf 942147) (lf 942147)) (node (lf 17249050865) (lf 891820483057057828) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386186381) (lf 1080943082922999824) (lf 103914386186381) (lf 103914386186381)) (node (lf 113813212455051) (lf 9298023806540972556346) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 972888576562495562) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 1062957271447273528) (lf 3227955) (lf 3227955))) (node (node (lf 56628003266567) (lf 963883575726948376) (lf 56628003266567) (lf 56628003266567)) (node (lf 7583932433) (lf 981897974504915022) (lf 7583932433) (lf 7583932433)) (node (lf 13724918087124272316500) (lf 7969759128750899150860) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3211625) (lf 9003074066341757288518) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 819740897712635932) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610195) (lf 1135026961187029076) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 7969840193544191967244) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 1116992774085738550) (lf 86321394720901) (lf 86321394720901)) (node (lf 1405189058262908952) (lf 963865983540641836) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003542139035) (lf 972858889748545556) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719037) (lf 9002920916466635718676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838659591) (lf 6862972500923845558288) (lf 5838659591) (lf 5838659591)) (node (lf 581699) (lf 981880382318870574) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1062954527366152242) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 103361072824358) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 1116978477548142616) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 8043699256020504772672) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416012) (lf 1062968266563772504) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3227973) (lf 1062970465587003448) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 8043600157037493141532) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 12818571320) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 8707836057283482812428) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 927853686511222860) (lf 9731956875) (lf 9731956875)) (node (lf 7010609527555859234970) (lf 918839882200645676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853197) (lf 107758515421220) (lf 14832853197) (lf 14832853197)) (node (lf 1056879) (lf 129749620146212) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 7527109330774125920272) (lf 6107144219) (lf 6107144219)) (node (lf 5839118407) (lf 8043645207327418089526) (lf 5839118407) (lf 5839118407)) (node (lf 7986798631) (lf 103361073111100) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 846770195413827626) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 981880382318559256) (lf 1564823) (lf 1564823)) (node (lf 130306960629957) (lf 8855401031261475225664) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 9002983988851651575868) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355835527) (lf 85764860043292) (lf 13355835527) (lf 13355835527)) (node (lf 11289920813158002606098) (lf 9150449837458353291292) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415255) (lf 882782499154460684) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255332411) (lf 1098959680723779604) (lf 8255332411) (lf 8255332411))) (node (node (lf 1187981) (lf 79167790186512) (lf 1187981) (lf 1187981)) (node (lf 11658630518499585654812) (lf 981897974504865836) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 17181671640) (lf 134148203995172) (lf 17181671640) (lf 17181671640)) (node (lf 2023663) (lf 107756703383588) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 7896125277042280857616) (lf 51129237020685) (lf 51129237020685)) (node (lf 860229) (lf 9298122883533751631926) (lf 860229) (lf 860229)) (node (lf 16846266603) (lf 1098986074036666436) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 882808885621522488) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 981890277923356696) (lf 319523) (lf 319523)) (node (lf 130855776895174) (lf 1117004865827668044) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846332147) (lf 76972793561100) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 972885278631592004) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624369291) (lf 119857706909740) (lf 13624369291) (lf 13624369291)) (node (lf 134153036513428) (lf 1116978477548601372) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120901717) (lf 1098955282677751820) (lf 8120901717) (lf 8120901717)) (node (lf 68727329235005) (lf 81370840236052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 7600761199080276983824) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 1135039055815114796) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 882798991828877354) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 107759119400996) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682645) (lf 8855401004873196158992) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416439435) (lf 8855355991966666555450) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630988) (lf 1062960575552520266) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506487) (lf 108858631045176) (lf 3506487) (lf 3506487))) (node (node (lf 10847144912192639614982) (lf 1135020364117164056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033618231379) (lf 8043744299713359953998) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 801717703244398604) (lf 16980549875) (lf 16980549875)) (node (lf 3342701) (lf 9002984000946279481426) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 927827290380140572) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 8855419057754612645974) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 7453367388276404027404) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 927843788759089210) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 67623924949035) (lf 837769590141796396) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126020867820241050) (lf 81370840555540) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664527069) (lf 8707809040083765051412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 8043564121643404345360) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 8043744282121173909550) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 115455096930360) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 1062957271447273510) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 102258474057752) (lf 188431) (lf 188431)) (node (lf 7315628109) (lf 927847081992372288) (lf 7315628109) (lf 7315628109)) (node (lf 7584211023) (lf 120953259155548) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 1099008059235991608) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 864780748316999696) (lf 1220741) (lf 1220741)) (node (lf 1433745) (lf 7084387479601361141788) (lf 1433745) (lf 1433745)) (node (lf 102762974726248130400632852) (lf 118760074371160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 1062926485121990668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222795) (lf 963883580894396494) (lf 11745222795) (lf 11745222795)) (node (lf 9224227823600260169882) (lf 981890277923356716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733389981) (lf 111057050353700) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007711) (lf 882798990016725028) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 9150422809263519252496) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 7896125297933001785398) (lf 127007486173319) (lf 127007486173319)) (node (lf 135255904018630) (lf 909834889686761540) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522845) (lf 8707746001783609655338) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 918834384642424856) (lf 2214830097) (lf 2214830097)) (node (lf 1062970472097464516) (lf 9150566950839874437184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194665) (lf 7969660049559096819724) (lf 7584194665) (lf 7584194665)) (node (lf 3293523) (lf 1098981670956892220) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9664774276) (lf 837759151358033948) (lf 9664774276) (lf 9664774276)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 1108004270019068102) (lf 909804096918732812) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599003) (lf 765693304271880212) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 918813493921251344) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472891) (lf 119852807913516) (lf 139101174472891) (lf 139101174472891)) (node (lf 17181638816) (lf 105015977410598) (lf 17181638816) (lf 17181638816)) (node (lf 2105473) (lf 6979780644) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 9298077826646756917264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 972886383981690950) (lf 16040943787) (lf 16040943787)) (node (lf 3375405) (lf 1062952873400696888) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 927853678659469336) (lf 1466531) (lf 1466531)) (node (lf 1071970524325265550) (lf 9150548943038434689100) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880243) (lf 846753699786440716) (lf 16577880243) (lf 16577880243)) (node (lf 3293533) (lf 8707854102468317904964) (lf 3293533) (lf 3293533)))) (node (node (node (lf 24740957921293) (lf 837765199141748782) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 9150548916650155622428) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 860280997248581652) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 7305757411287486660628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496403) (lf 8855139796094808195088) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564855) (lf 9297978763947629002798) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 105014769811498) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1062958370958917668) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 9150566924451595370512) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058123378647646346) (lf 981886979388637242) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 972892974609006674) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473723) (lf 990902974870536248) (lf 3473723) (lf 3473723))) (node (node (lf 58827831894059) (lf 136347495596056) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020455122562727954) (lf 8855419053356566134862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 846753699786588172) (lf 16980549861) (lf 16980549861)) (node (lf 3441009) (lf 9003074072938827055186) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3228021) (lf 1099008059235991656) (lf 90119)) (node (lf 129205167055019) (lf 1135024762163740696) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 9298276019115222040654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 972854491232010252) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 95668451049518) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107989974220161174) (lf 9150666010240467468316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 882786897200971796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 7969876226739257507860) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537312403) (lf 918813493921415184) (lf 10537312403) (lf 10537312403)) (node (lf 96718788228421268288241696) (lf 9150449847353957941294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 882803389875388466) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 1098997064119549988) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 85764859985944) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7315497035) (lf 9150566947541339553850) (lf 7315497035) (lf 7315497035)) (node (lf 139104396091621) (lf 1062964968028889170) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 115455700910136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 1116978477548273692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672078421) (lf 9150666044325327929434) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440295481) (lf 9002893890470824935436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 918820095555379332) (lf 927847087293972544) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103916399648923) (lf 1080963973643681836) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 12818104356) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 990873288862040084) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48932092846101) (lf 7527091316375616405520) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115943859833552900) (lf 7527109351664846848054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 129755190755384) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 972870983906426922) (lf 3375385) (lf 3375385))) (node (node (lf 1319063) (lf 131948911886360) (lf 1319063) (lf 1319063)) (node (lf 59929625468941) (lf 9298086860234290741312) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 129755190755432) (lf 16175194319) (lf 16175194319)) (node (lf 3260747) (lf 891816087292264508) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 10939105304) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 9297996768450533867548) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215151126) (lf 105012755988492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437720) (lf 846758097832935444) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7600842263877932630150) (lf 1080983768276009050) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064438813) (lf 112155823800364) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763637916) (lf 120959097602084) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 1062942977795899428) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 7896071233846752313360) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 9150512902146787754038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 972885278027612228) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1062942977796407338) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 1135007169977434136) (lf 10805813393) (lf 10805813393)) (node (lf 1062970472097415308) (lf 7896134317226884448332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1990771) (lf 765688905285795852) (lf 1990771) (lf 1990771)) (node (lf 3539285) (lf 8707773037675025088580) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9597722763) (lf 1080953531236483100) (lf 9597722763) (lf 9597722763)) (node (lf 16443220147) (lf 927827290783072284) (lf 16443220147) (lf 16443220147)) (node (lf 1777753) (lf 990896930777956364) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 846758097833099284) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1080943082922508304) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 1080981565829988396) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 118760074313766) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 990895278289027108) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 9298086833846011674640) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 7896071256936496496698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 1098987168514957382) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 972885277557686328) (lf 3457327) (lf 3457327))) (node (node (lf 10773348923200854310916) (lf 1117004865827602456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583948817) (lf 9298239989218691383372) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 6936741460621285212172) (lf 2007157) (lf 2007157)) (node (lf 3260771) (lf 7969939304621831503942) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 1117024657037197336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 1135024762163740756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1098955282677432332) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136398098436) (lf 1116988376039227438) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524279136281) (lf 864786790262095916) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 945860935041040404) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 9002893894868871446548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1677910023) (lf 1080943082922672144) (lf 1677910023) (lf 1677910023)) (node (lf 17248559293) (lf 9298077843139431333934) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 990896933328093234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 846770192460890150) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 918820090991050776) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 7600977398250670227520) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 990910671653404760) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522881) (lf 1062968266563715128) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 8855220867485170778140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610133) (lf 105012756471820) (lf 64327403610133) (lf 64327403610133)) (node (lf 66527500640313) (lf 945832894541742092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239499) (lf 1080969474624847936) (lf 3154239499) (lf 3154239499)) (node (lf 102816351084699) (lf 918836583665713196) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 105015977410596) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872510601273245884) (lf 9003074038853966594068) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330573028833030774806) (lf 8855256889685120040976) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 125357547602052) (lf 7527136373262611120182) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 972882535489667132) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 7748479281151949111338) (lf 3490073) (lf 3490073))) (node (node (lf 1269903) (lf 918829986595848216) (lf 1269903) (lf 1269903)) (node (lf 130306960629963) (lf 1116998268757901376) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911055) (lf 1099008064269221996) (lf 16040911055) (lf 16040911055)) (node (lf 3211601) (lf 945859282820808764) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1171591) (lf 112161125400600) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 105012756152332) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615707) (lf 990873288056274964) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 1135039058432458864) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311917) (lf 1135019264605519916) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248788697) (lf 129755190755364) (lf 17248788697) (lf 17248788697)) (node (lf 2056439) (lf 97863514603556) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 9298023783451228373008) (lf 18143888187405) (lf 18143888187405)) (node (lf 729159) (lf 1080963973643927606) (lf 729159) (lf 729159)) (node (lf 8255266859) (lf 107759119622212) (lf 8255266859) (lf 8255266859)) (node (lf 3309861) (lf 882803390479368242) (lf 3309861) (lf 3309861))) (node (node (lf 1319057) (lf 927847081589604376) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 963882476215369804) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 882782497342259212) (lf 8255332403) (lf 8255332403)) (node (lf 3490135) (lf 8707809066472044118084) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476787339) (lf 100060054863916) (lf 11476787339) (lf 11476787339)) (node (lf 16376103090) (lf 9150512887853136592924) (lf 16376103090) (lf 16376103090)) (node (lf 8120901719) (lf 1062954524816015372) (lf 8120901719) (lf 8120901719)) (node (lf 70926889558077) (lf 945837291111645204) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013723795) (lf 6420169578360718196752) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1117012562409111596) (lf 1564735) (lf 1564735)) (node (lf 942115) (lf 134153237332006) (lf 942115) (lf 942115)) (node (lf 2105597) (lf 945863679390810148) (lf 2105597) (lf 2105597))) (node (node (lf 121508719730843) (lf 1116971880478834704) (lf 121508719730843) (lf 121508719730843)) (node (lf 129207314784459) (lf 7600977394952135344186) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 990902975072010314) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277107) (lf 1098986069003108408) (lf 3277107) (lf 3277107))) (node (node (lf 56628540137479) (lf 981897974504865816) (lf 56628540137479) (lf 56628540137479)) (node (lf 925713) (lf 1080977167783460942) (lf 925713) (lf 925713)) (node (lf 13724936101522781798484) (lf 765688909446594572) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178861) (lf 9003074068540780544074) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 837755296490553372) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369429) (lf 1117024657037197396) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880247) (lf 846753702739410956) (lf 16577880247) (lf 16577880247))) (node (node (lf 112709673787525) (lf 1135007172595253302) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 981880382318559276) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 990896931314827284) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 7969939277134040809492) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838921751) (lf 7527055287578597376016) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 1080959575597416494) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1098983324385181746) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1062952873400696870) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 1134992876326060056) (lf 221199) (lf 221199)) (node (lf 6241755205) (lf 8855355995265201438784) (lf 6241755205) (lf 6241755205)) (node (lf 1135037413930598604) (lf 1098997069152944216) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3260741) (lf 1098999263142838328) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 8855256896282189807644) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 105015977697340) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643491687329514818043960) (lf 9002983962463372509196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956871) (lf 112161125466188) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 927847081589604396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 108864469516324) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 801734195516096548) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 7600896307069098344464) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 8855301946572114755638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1098981670956818492) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 8707709972986590625834) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 1080959575597105176) (lf 1564815) (lf 1564815)) (node (lf 121509793800333) (lf 9150548936441364922432) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 666609714423037964) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 990895279094595644) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 89620667007004) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 9298023790048298139676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 891817738975625228) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 81367618863124) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 819734300642705424) (lf 10805715085) (lf 10805715085)) (node (lf 11658900736126696767532) (lf 1080977167783411756) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14765719712) (lf 105014769303590) (lf 14765719712) (lf 14765719712)) (node (lf 2023615) (lf 108856349229092) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 8043699229632225706000) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047159877) (lf 8855419040162426601526) (lf 7047159877) (lf 7047159877)) (node (lf 15906726091) (lf 1098986069003329604) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 972880879511109688) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 1080969471201902616) (lf 352291) (lf 352291)) (node (lf 113813011087502) (lf 1135019264605585484) (lf 113813011087502) (lf 113813011087502)) (node (lf 16443662547) (lf 1062926485121433612) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 8707836088069808390212) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624500363) (lf 131948912074796) (lf 13624500363) (lf 13624500363)) (node (lf 16376103060) (lf 1134992876326518812) (lf 16376103060) (lf 16376103060)) (node (lf 5973385241) (lf 105013292859412) (lf 5973385241) (lf 5973385241)) (node (lf 68726792364093) (lf 1062930883168108564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 702640712344371216) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 1135043453861691436) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 972882534281707562) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 1062957271447273508) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638221) (lf 9150548910053085855760) (lf 103914654638221) (lf 103914654638221)) (node (lf 8634058124478226456770) (lf 9150503897146556252218) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630956) (lf 1062960569982378058) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277113) (lf 1062958370958917688) (lf 3277113) (lf 3277113))) (node (node (lf 1400875) (lf 117653516222488) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 8855401038958056620110) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 6936777489418304241676) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 990907373722501202) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 85767544471580) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 9150566962934502342742) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 7969876222341210996748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7526974222789667537028) (lf 102265520816186) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 94905178124558541550665770) (lf 864791188308672556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820175514) (lf 1062954525352886292) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527037) (lf 9002956945263654748180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 8855220860888101011472) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 8855419035764380090414) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 118760074313784) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 1062968266563715110) (lf 3178773) (lf 3178773))) (node (node (lf 778263) (lf 105557411594264) (lf 778263) (lf 778263)) (node (lf 6241755149) (lf 7896134310629814681664) (lf 6241755149) (lf 6241755149)) (node (lf 7584210991) (lf 1062970471157170268) (lf 7584210991) (lf 7584210991)) (node (lf 3457353) (lf 7305793462074738245692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1613957) (lf 918823943845543952) (lf 1613957) (lf 1613957)) (node (lf 1974447) (lf 7527109337371195686940) (lf 1974447) (lf 1974447)) (node (lf 102762974726248130400518164) (lf 12818645087) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956283609) (lf 1098955282677825548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706443) (lf 963883583041880142) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 1080969471201902636) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 115461539381284) (lf 16980353229) (lf 16980353229)) (node (lf 974959) (lf 891806189405683748) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 9297996761853464100880) (lf 14698127515) (lf 14698127515)) (node (lf 127008023044231) (lf 8855355989767643299894) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032807) (lf 909834883244310596) (lf 8121032807) (lf 8121032807)) (node (lf 3359007) (lf 891806191687614506) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 927841584031383576) (lf 4362346525) (lf 4362346525)) (node (lf 990904631520952460) (lf 9298140903429819285568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242088) (lf 666609717644263436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342675) (lf 7748524331441874059332) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 864780749122306076) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 8043699236229295472668) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 945860934504169484) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980598971) (lf 6936741465019331723284) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 927820693310210064) (lf 5570207763) (lf 5570207763)) (node (lf 12685107357) (lf 131948912214060) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 107764957872166) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 129749620293668) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 927820693713305616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385855918146) (lf 9298276005921082507318) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 990900776048754758) (lf 16846250187) (lf 16846250187)) (node (lf 3391789) (lf 1098981670956531768) (lf 3391789) (lf 3391789))) (node (node (lf 1315075282931302404) (lf 112155823800344) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 647245) (lf 9298122895628379537484) (lf 647245) (lf 647245)) (node (lf 16846315731) (lf 882782497342275596) (lf 16846315731) (lf 16846315731)) (node (lf 3318163) (lf 9003002007648207601732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 864786796906020910) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 9298122869240100470812) (lf 65424633258023) (lf 65424633258023)) (node (lf 16644776150) (lf 860285395295158292) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672121417788) (lf 846758100785922068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46731190542357) (lf 9297861653864642740240) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564847) (lf 837765193840148526) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 93465468461098) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 990907372917112868) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730837) (lf 9298140877041540218896) (lf 121508719730837) (lf 121508719730837)) (node (lf 8634058124478159274122) (lf 1080966172667183162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623227781164) (lf 990907379560972370) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506491) (lf 111057654333496) (lf 3506491) (lf 3506491))) (node (node (lf 90067113590792198824411146) (lf 138546787287064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438020456222074355730) (lf 9150566958536455831630) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 882782497342423052) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3457393) (lf 9003002018643323879512) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p28168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7c80a509983b6426282cc2fd20b1408602290208e57205c39547418e82068a3e7c7e10f9d1dce40b87729e3708cc037820c8fdb14a43f64e978b02161c2874659828e40da060c1dd0cbe196413140bd818202f40154e5b9cb61054217842b1d09396e72d8423083e3a1a72dce97086e3f22205c3210815396672c8e5b086e3c6a72cc423083e396285cc1bf058642de099815ea16b108c7e550b3886e108c7e6473d8f221cf2858c15f044a0572779c1370cae0fd42434eef8cbe0ada725ce4b1dde392420e8ef2865f00fc19750af8b4a168c2874815902e2052856ce8f1fb2105c7e850ab9d523f7c2108ff8a1531b2436786a48817178c07b840aa14f0c7c2b1850e8aff01042bf433180860cc215cc2fb05714296076840c84ab076412a50a395d20fd45774eff864203b42054e4f8cbe0ae2725ceff1c9610647274eff8866108477f50a19732298c1618b76a13f1bc4188509d8642102a118c0ab046113160e382e3098a426a15dc2fb0575426e09e8188a133158c03b820ea11f423c84a41ff83ae01840ff50978b6216b4287509583ae018410150938df21372848caef150601f44be508fa05a1c32846c6cf0d8e1922845c6e10cf9421e0199086a113075c0328202a10f147419347998fbe1e62842c0df006a108c826904502051c8e3ef8722a1071e6c392c7830e4942060e586c720ff130426d507d89fa13fc335507b81760f62838c2f90df60744188506b8df6136a834c59f05ee02ac117505f904620943fd505b8dc60c1a819c51b0ce615f27c5c0a70dd61b6a7bdc6fb1ef51da640e87689ef7074426e428185ea0a023b1c11f005604e40dc4735905e1d8a32dc8250e69029e32d86590a1d028e0518013014d3dc6036837a9e9703148194f1380da0df23abc657026e0a820c6c2fb0cd21b6a0c5c18b034a06323a9c43701ba0412382c51903c9009e0138f8c8c9716f42bb46478c961b2432346ff82fa0292277c1e309c213b6836874a87971f244178726874f19c41d3857c804f417c7c884fb09f213dc2798d1f0e0a006c011805f004e139c27484ef0b92172c7c18f4b20aa3d9c2948ed91f1e0f2c2768f7b00ee01b47938e070062416c3a386ff0ea61d5c10182971e26098c13c81f5009a3dc41a3845908ae0a22276c70520aa3d9c2948f8f1db20f2c82f8f91004e17247c184ed09d2017c011851109f213dc2068481070e16f41b290250af11eee0c080a6804f009c7c7852920910cb635182ec804f3b642b2870520be14b4013832c8e0f13c43f7881d0fc5009e2a48387004d0cb67bd8f130e0a01b4703803100ee3c9c2a5856520be14b41e581d30036004c28884f909e614c40f187470dfe1f8c27883151ee20d141b6832c8e0b417c7c8851109f613e427a90691db2074c1aa8f670a5200fc7c7802b0e0a39c401a90711e2614c483587470e9a1bfc38387e310121fc47c587bb062e152427847bb9ef60ea43dd50718b92172c7c180f71e951fc633884350bdd1eee3dd837c8e0b3c4c82f8f9120d23b6427d84f906aa3d9c01f802b01d63d2c06d81d30b9614442948f8f0fe21d1c37f80ed1f061c1420d8f8b0fc60c6429884f10a923dec1d4832c8fe3074c68f81e71c0e078411090711ead079e0e980310446079a382c3190e8e1d2c3a686ff0e0a1c1c3da87f110120ff42f79067090219b43388f571f1605fc2638381076e0ea47038f7b044616f483cc5490af141de01d80d5014141d60e9821303cd41ce2a5821d0af141c60bb817b206a033404e506f855606e2836c80f0fe105de0bb80d3013941ae0ea851103ca3b62834c05306a23dc2833c6730bdd41960a6810aa0c71fbc2bc47098f321c24830c74f03c5417e2959049a0aa3d9a3ddc7bb086a108c7c5848b1f051eee3dd8809209217bc3388f8aa0bb1c1c40485eea0b714440f150598c3a048414350578b7a15e282ac3551f19009e2948f8f1db20f2c7c6851109e6017c18b85bd004e15e481283628797085c1118f2700d6381a013c02700360f241e583451ee1414e0be810aa0a3148401b8437064d0cc61db8330a09f108c06f8104a09b148c0f3504b8c3a048423050498902122c7c183190b92037c1fe5047820a41163a687218fee1c82821c1a30fa620943a047a18f42207438650418226181c81fc12f207b18e481dc72f0fc2206281bc65d093915fe035809c8af70c7c81b44e18afe13842bd50398a920e442be50378ac601dc1bd503581d2039c0dc50338b660f621eec5b307b91abe18d832c8d5b1ab436386aea06320743d0502f86360cc23cec6ff0f39408618d9020a05b20743ab502b8e0e1eea3f6c3b506611c0638087ec8edf1c1c3b750298f4a203c3dc502786360cba3aac755103e1daa812c7a1103a1fba811c81f0ea9408629583308f531c243d4476d903a1d4a3acc76d0e37203c3ac459990021c6a08fc11b023e00aa2cac59909ea165280fc11d023200aa80ec13f0939406e1b483d8834306840cb8651054619fc80cc779105e2082184c2f10611405e02c805b00553df603e80ca9ec7069c0d6818887270e4c7b4838f1ef90e4e1c983a31ec5405609d813f06f9404e8098f81074a3d8a809c395071e3db20bac16b02ea06e2808c43108323e22807c3591f45078e0e981e2a01b1b34363813d0571402e7ad85bd1eb9402602183ad0661) (q (ReplayFast.packedGroup 6 0x2d405b802aa3231bd426c513f8dde44fa843d0870615463e0998651054146360e8906a89b3072c26c518b839e137288bc2d303f2445a8c4c1130c0e111a8c3c5e704e943b616590ec965b150c5964f9d9f3a3e6431690069f3b18a43178f9ca30b15b43415183824211928c0c0f501e206e209dc189213604ec1074b3da06a00f408547d18222044c59e47c7827a0b7c0c147c18c9e1294845443d887a1f043e387d10e62121c0ca812aa2ff0bec09e81b8a2fb12e426d517b827a0aea4b2c96507ca0fbc601496593020f8c4b251798b6603141ed50cb817e432a8bbc2c103f243a2049c09306da0efa8bac2a3061245ce3bd8786a2e301ac8b7c559041945b609e8e4ea2d7195c8345169807602728b3c561041d4596327867e8eeb1cbc3ba50efa1de05928abd15702bd458e01e805c834307e40d0515586420c7c24d506983f241a48aa82a286e30dc40a3849ea2c30da48afc6c70d96127c8aec1af07b1456e410908aa2b343ac0b051578e761dfa8aac77b0ec943b6099865121da05828a9d0eb0cf94546020809ca227072c889514f807a20c4015514d807e1aba8a5c72b0f120c2a8a4c53b068d451e2c585c4a28b04fc25c8188a287052415c51418492165289fc4bf09b544f607f815ca2770eec26d513983961304889513787ea121289ac30922670584898c73b0f191d8e09c813b202d025604a8762a22b04cc88a512f827204ec015511585964452896c111025d44ae2eb8efea2531b2436786aaa24f1c543fa51258dde197c35551238c2a1b6a2eec5dd0db544862d0822ea23f1c043a4511d8f521d0a88dc65d096e1aaa88cc74703c5437616890dca22f04cc88ac6510545444e37c84daa2231564105510f8a56409a886c6e322170c24884c67f220f20243c3510583f20a8a86dc6ef21b5440e02186aea2031bbc25f90cca1ff079487ec7510f3543ee18390f9a09a04ba87bd01f051143d633484a0a1e703fc09650f18c16045c22450ef8e6e1cac09647418cb61d02876c67f21d71cf441550e9826e195c15150e79bda088c7a250e58e761dd2871c529065543868438308a1bf044c09750dd8dc60c2286dc1cb0986136a83fc1cb20fd436609f849ea1af04d425490d58c9e1222869c7831051434628f90cf8446079c276857ca19b073c26d50cb86da01e2820c7f90e6a1de4820822e8343194433f81a110421cd411750c986d2431e0a48669093d431607f815ea18704ac39887d6a18306fc85fc6e9061142b62cd822ea10f1c743c650858f0e0c2283ac0bb2035416e03680a490071e3c40147938dfa1e4a826c72f0f1941060cb82a29efb0fd42434ef38c9e121a41ac099030920ce037807707b120c60278051037120be25184da905b068c3f548258b4e1712411c67d0a3619fa40fc4732081207672d90ac8fe3146c3f848178a46419a1d3c51b074d203e0de8f7c9003132477947e1874a421a118c2f704611f7e178905a8fab074c84247bb806a41323c8c52320e91c160e9870482ef00ec0bb475387761eea1fdc0370ea509460ec825083bf074c0ef430b85e20c2a117c2f7045d080e0eb82028403075c1004367862e0d9a0fac1d503e907c60ea81f083e707540f94363862e0d8a14fc2f3053d07960e981e483c3074c0f0425783b2095a129c1d904a50c1e1788306860b0bc4182430385e20c0a193c313064d0cde18c83fa862b0c5419b43f786320fda1ffc31907fd0fe618c83f88913132424444858992121239fc7910e7d1e3e3c8878e8e631e4439841a38fc2068a39dc7e10e751e0e3f087d48e3b1f8438e472f8fc21cba007c783001d1d463c187508e2b1e0c38a47718f061dc23eec7df0fb91ece3ef87b28e271f7c38947bd8fbe1ef23ffc8010ffd1e7e400879e8ecf20043b3476190021d823e2c8170f891f3640b87cc9013209441147d3904a1f4a3e1c8250f851dee412877a8ebf20943af47e7905e1f9a385c82f0e151f4641787d08f9320bc3e44779905e1de23fbc7f710111f6e3fb87da8f031fdc3c047778fee1dda3ecc80f0fb11e9640787a48e1f203c38747af903e1eba3f1c81d0fc51bf640e86fc8f6b20743da46c5906a1b123f5c8330d891fa641886c48fcf20b436244f18fce13c23f2c7e509e11f8e3f184f08e8b1fac27847438fd213c20d1c74303451cfe3a281a28e171cfc0d1400f8e16003a381c703001d1bf637e800ea17b0f1c1be50bb808a40ba150c2f305410a8e17982a2890f132424344478996111a222c4cb08891126265844886c30c5c1b04365862e0d921afc31706bd0ff618c83fc9e37076c78d47ed86361fb2777c2fb1ddd0cbe18d832ea13f0be484f433186360cc2853c1db214d393e17d8e4e898b026426250a586424292844c55121113c4e18f8f12a0a30c4c82841e78a3e079a3abc2f30ead3dc618f8f7084730bfc11c420983b60822106c1db0419082e0ed820aa0130c7c804432b86360caa1bfc31f06fd0de618f837886ef0c7c1bb428585fa0a12144c2fd0511101e1908406857b0bec15e42b785f60ada15ac2fb0569083e0ed820e881f0c842074409864210221a3c31d068d0a0e17e8282850f0bf4143426383ba098a108c1db04210d2618e8348868b0c741a24341863a0d021a1c31d06850dee18f837a86fb0c7c1be440d86421032188c2f90621406e2d3901aa02b) (ReplayFast.packedGroup 6 0x4876131921b802a007402e5219804602822bcc54b0af1485e01d805d242b006c0505213802a008c04f51fda41a0354635511f81b647f2833c1030bda414e17e82f916670a3c1488b329aff48346a6481f83ca172421180df0e8e1d3c3a687b50e461fdc19b904f020617b42f781bb0dbe207a678c4230b92419a40bd20d102e35320fec1eb03fa1f8a40bc039102e2036677880c902f00e413291e909ee14142e3826923aa33c462f8c7318a2107c2f788170cda0794637874f0f320c9c1c0859699e309948f485050b8e03ac13491d5008235fc6718dab0bde447c678867520a633e288fcd330b8e17bc33680390f22205c3a78799064e0e046d38d8989ee447a671c2fb05fe338a6bfc0411b12010420f843120a635fa6c4cd890832414c6d152118c5617b2906c3552419483e1d983a6a41b314c01d80d506a234e4905c05300b948263a88704a40f13b42bc4cdd8af233743fa520598a608546794d718a96152467e8cd71ae146b636c86cd2359480e6258cd718b548062eb909ca3ff0a2c48151fd81be0bec17e91d504c617646c44cab81ba037c65591d5197d47ee030806319e6335c69e51f9851e0a4454f51f789fa165a8fad1f50a32145c65951f59a9a149466551f382fe0bb28f8c17f021547be3808544a3db149c2ff85050b1d47ae27984fd0b2547a617d82fd23cf03ac13151e5a07604b28ddc6750bdd468e2ff911f8a0a165a676c5270d3a17fa675c48b080d32de665834d196d33a688f854499cb099c6954ce380d6084266fc061011133763a881e299af0bec17f8ca78ac601dc10847cf8f9e1faa63dc3870af131262a8836291af279c3f6cb4105160a3c5cc43b991ae0a3446d43a78aae3c4a198c33118f61fb467491e519be01141d383b9073a33b4294902e87730cc463d91e519be0e9c022902f066231ec8f28cdf074e40843f686d30db21b342948ceb0b8a33b435285bd19ba2f9a1d3d1e519be329c1c083a7006231241dc8ced0a3e46ec66e8ce320621fbc66b857c99c7479466f8ca7074e00c462483b919da46ec0d887ed0da60eb424f8ce300060e04674833118f60d942418ce5214a13dc19743a7a3ca337c1d38ced0a5247a21d3c38123ca337c3f68ce9194e0e9c62483ad19c633748f38cd7a346085c66b51e78a3e078c276903899bb1fb4674833118f619c466e43a7a376329c28f87ed19d20cc463d822303ce1d2c836857d074e337633b8cdca3bf006c04f50ffa1fe0c9a677c75103c91fb63f691e699bb33741358cee8fdb1fb41988c7b23af011435751c18ea207823f6d1c1066231ec653838123ca337c02287ed07520edc6768ce31892147c8dd803103ce018c8e7c7470e9e1d2c818871320da0d8c04483e70af13366898815e8ea71d3c389808c866333641988cef086e337c3a9852919da46ec27a843519d247048e78ceb0e9641b42118ce5194e148c2de857907020e841c38c4919c633862458f128ea733641988cef086e0cbc66f43318d9a06ac26d875306623364279852b19d6337c2108ce5069a3384673c44b19b7014c1a347538662473c3a3903119b20bec17f832f19be108467285d719d60d34670844b080e4274240848b00460074671834709fa084466b832500ca15441b24331a3ae1d4c6538035239e1d3c391810119b21b3436b8ce7085a105c66f8ce5066214ac2eb8c4902a6337435086490bfd2dae1c0832a8ea7336466d91a719be10cc674875305220a2c17e91c119d62aa42fd832f16d533668eb8ca7006a1d4c17e91cf0e9e1d3439187f70206477c66c8cef19b60a2c1488b510bf647a266cc75319b217b41488cda97030b0c1688b80a3d30cbc8f3ccdf23cb0d5467551c1994e0bec17c91c12346337466b8217042a33b462491e38d4647860c082eca39f329c01a91cf23bf329c28c8ceaa39f079465351cd83020bec17c91b18d420bb2198c52b06612c1e1658aac8ea7336c583875323992c1e5838ceb23622dae1aa8cde960f1d4c17c8ac08ea733ac17d86cd0dae0bfc17c91c12346337466b875318f609ac66d8cef0c8618ac5b581f9160d1d4e65391a319ae0854624821719da470466e8ceb0a3200d48eb803b01aa1d4c67481e519b61d3c3a687230fee477c677869f0a4e473c0828433238e337a8efcca70a3218ac66c84350bd9468e65391b7237e468a8e7c14d05f60be40ab91cea3bb0bac50c51db873215f28ecc5d70bfd473e1768cdc99b3172c8e78cd8a3af037c06e8ce519b2475617d82fd23a703dc2f18262a3a3155c2c751cf85f60bf42e385c904c603dc67251cd85fa0be454f828f133d472e14789daa377152c8dd8cd6a393077c8dcd1b90111471e1dc902e8eb3000c00282030eb2095a8e0cca70442084c8e051c597820a3c59b51b785f60bfc8db51c395820a2c55451c199da335c8dfc2fb05fe44428dec061011946ee17d82ff0a8e1524108807719c546e6387874aa36f01ac10451b58a520ed419551b3a08a07928d8c6cd0dae46be8d38642a35b17148d5c2ff05f209328d4c44b1dfd469e295832ea34b1b3436b8642a34733b41118c48a343175c852518988e646222f0c2f30ca21f9a202c40508c917762f085dca33f194433f519d8df243328cdc60708de18c28ccc1cf2125465e0d684a0a32b01c403383c0a32702640e38188816f0524334849c816b))) (q (q (ReplayFast.packedGroup 6 0x7920fdc307196e18d2093c2fb05f2478a023c795074e338c0fd8d0518a6321401a80dd024e351432580470e8e47d40f24047866206dc17f82f90eda1da412a84e70b8e17440fa8d41008e013469c803b01aa112c1268407213a0d0c80d92188eab148c2e581e504aa1c963b4874689bf1c943a381e509c6137c12a875503e11c963b687690e49192e1d385bb9a0a0cc41fdc27b1a31049e62983a71a0a049c64282fb05f210bc2148d5519163522093cc8506620bf468c827b024d07ee6718795074e0cc417e80390a4a0fec6268c4501ba07ec6258c4f04f607943a3876d0ed2095427385c70ba207d462f8047009a315c2dd8c63085a049e09389c08b770bec17f844b068e427427e8023042107ee0fd8c4f066209ec5944577a1ba1c2c3c241fb81ba149401c8421086610b421b8c5f18ce318c63985d7189e0cc413d81e50e8e1db43b4903104aa094427484e703e207d40fd8047009a315c2258343080e0f24240848b06ce316a1fdc2fb05f20fec2bb8c7f086610dc6878c8b1a2d15de1fd8c7d0aee16ec2198c9a8b770fec63e85771936366c21b91cd1b5515de2dd864b192e060464083310a62149401c827b03ca1d1c3b6876903ea002412a85cb0aed192e19885310a4a00e40db82fd05fe0be42188419084a328c6478c930bae320413d81e50e8e1db43b481f103ea0024023804d04a2322406a81f908960d0c126840720360c9455045bb8a4a00e4219843703ca1d1c3b6857703020cc42988d2104f607d401d804701aa01722bbc3310a4a00e40f2874b20da0afc17d82fd05f20bb4336864b0d421a7c6908d9f04f6085c2a58577153a2a7c50a85bb0536327e0df91348c970be417d82ed0cda368c3518daf042e152c3254c7da36e0bec17c8c7d086610dc67c8d01191706048d843fb998e33841aa8c8b193e0afc6d5852500720cc40f285cb01ba1d1c3a7874d0ed21c8c3cc87f704aa095c1fd8103064e17bc2f6827b04fe0a6c0dd847b09621b7c0b08639102a1cda64fc3551935322e6458c9f18fe0cc4594827b1901327e292803906620bec17c8c9f19a60374594827b1a4e1a7c176814d03020414690872107161e5c1934b2985f60bf417f8b2915f607e45524cd38a4a00e417d82f91a2a1a7c17681811a1e0e2c87f4c9f8a4a00e410b838d0e11322e64f85250072342464580dd19a635d410b906699a7149401c82fb05f21a7c9064c9f80da47846698c9f1a2a149401c921f03ca1d3c3cc82eb064e0e0401d80a4a43f0374292803905f60be4906c2ed029a46ce8d9810499a71a7c66951fd8a4a00e40f147098e120c9a8f0c2170a4a00e4833c1e320ce1d3a8edc38d0a9215f2829c2130442312c8df8c6e99c70e9c136429584f60a52670c3551a21334e29383b3199f155c2cb4cc7a36e0d5467e4cbf8e9e1e641934cbb8a96476a65bc78f10351e563ca8cb2995f0ec46704cad84ae1dc43a24cab8dce32a631a881b0f1e0c2a63bc6e706152ace1688ab296cb010440fc0ed0215205e17d82f905d9202e27a87f38a0a17fa3cacc4701aa311c01d805d00a632da392c1f109ce09521d3c2fb05fa475440b881f1966311c65f83a719a609a42ec826718ee098c88f8421002a008c39280d501391c96392852718ee00dc0d581b1029a061c082869d07761c843cb83270b2e155c1c18cba8e4b31dc65791b71952333c2a5821b073200dc17d82f9064e1e6c3ca872520da04142be82d10f7b0b2c5b243a7902e32cc40f8c47074e47a463b803705f60bf4131802301b600548ea8cbf083e17243de85ed0fe60e04828879b0e4a040c8298cac8fe7205c8ea8cbf0b92207c6238cb3083e0e9c8f48c7705f60bf4131801501b6008c01b880b1956333c907848107fa1efc39287f29957205c8ea8cbf0b92207c6238cb3083e0e9c8f48c7705f60bf4131801501b6008c3de85ef0cda0be467887f123c1202e65f841f1976202c3cb838320a1202e01b87210fe704140a680a48f7b00dc20f880b0e461e640829051029a19d61c080a4874f475465f841f0b920c4c2828ce319521ef466783a70cea32ac2f788050f6a0ff42408f13197615443f94caba3aa32fc2e4841f0a0a338c65491fd0ceb0e041dd83b3198e32ec032855109060ff48148364874f1ef466791d5197e107c2e48005195631dc1328caf074e1e5c3fb85ef0cda19d466383bb1b110e9e2828cbf083e1724189832707020e9c2f791fd8cda36221d3c8050082338c65486d303621fcc2a88cbb00da0e9c37f849c8fe70cc40ea87e30a62332a3dec50519c632a48ea8cbf083e152c3de8005195631dc1328caf0ce6086c3f990678f320e6419347bd8a0a338c654854b23aa32fc20f85c923fa31dc1328caf0ce6086c2f787f3100e1ef483683fd206612041c09066a3fb14148ea8cbf083e17248fe880b0bde19b490651fd8b9247f2906c2fb05f219cc33891e1995e478466351fd8f3247f41c090508fe71fcc8ed51fd88421ef43cc83fd20a21204833c38d1e2632ea6bfc5311a99207e40b8cb30a2e332a40bd1f505f60bf490688171afe47f4910881f243e31ca40fcd7f102e48348fe9221188a475462f842101be00e42e481e5103e1d3c3a687230fee419a910d1d51936360c910842101be00e40f2874f0e461e640829051029a0e04051522185f60bf46d5921f8bb2) (ReplayFast.packedGroup 6 0xb7c12c82b8a6170774142528da51a04b2984c4af231e0b2c0999156a46316bc9185307944a0b4457a53058dbe17a431a4e8d9d3a104c746530389824332980c6d925ff40d408552fd82920bb281dd03b246d4be697c89a908ee2b8297cc47b25f14bee2a183251d154be623a89a48117150c04552f78082042a97ac25d05094bce36586d50be6190a978c321063a11728e1d1f92385022e146808a8c77195c09b84868c6f18ec3598636a5df04fc20652ed858a1944975c5e90cf94aee23192bb08b94ba6037820ca5cf19f4875d0eb02bd4b7636f92dd0c754b965ea83df17e14b8e328829ea5c3268c1ef89a09fd73fac7f183511f894b7e04c83c6a5bb204c34152dba3ca18d296cc3e507d62b1296bc25920b14b560e8913ea5a7045c22352d18d464632967cead06aa3a3a966c2db04c609ca965c05307ad4b261a58ef4a58f136c962c1a509394b0e1fa8446a58311ec23b8c1696bb0a441458b5ca57f182c22452bd87c60fa456252bb8236103295cc1ad050d0a060888280a56f127c24c814321394ad630384489027202440952b3822204b2958c4b7093d4abe01c832684bf09cc12f82eca55b40d409152ab8c120a3c31c52a981e606e2952c0bb25494a9e3048111207d4a96034806d247249d41eb5013a02638346ff838d1c054a8e097903b0c694a860908288a53f11f432441f38a6e07ca94ec1a709b94a6e1f783e312114a660df82d10fbd4a5e8008e33074a3f5294ac7d30f0d4a4e0188ce319bd4a460188ce300054a3e09a915922c90596152827282c7058c0c78164989f1b443658c4ea51b06540af528b886e1c22944c2a505d94a1e0a09016a50b1b9c87d446f88de11d44fb50fb838643ea0b6c06902d94a0e01f805ca50301442325263a4c63bdc1cd8dd6a4ff2f4c2b68bd6a4fb12ec352527b82920af281ec609207a495293cc30724ef32dc31c527580ae114c1a352738ade02146e052718da21b2c25f86a4a0a70044829416d82da027292ec01324b9189631287e6a4df0a344cd526d8d961b542fd864285570aac107526b866a1122934c4b715d943be011809c811f06ec877408b8c1218e2001c08f0006022a933c13d057149961d88f70a4c70e641d08dcea4c301ac050525f959e2abc1628ab4a4bb006c02e525b857645ec0a280a4a4b3071c0c1525780a60d12656c31919591c962e887249a030e1c68052118a2a48423cac3a70f29483628f920ca3c301848f04d09806e34226a2c46f1a89322e0188c8a98fb144c63e51858dc2461292ac1c122591c262928708a4a703548b452198a4e4862830c03320c11eee0e987ba9b5f00cc6d751db8a3a476a637c51318dd477617391dc840308741005251823a0a22860c2cd2181101630a8404a31f0b2c8c7517d839645f286ec1bf21b945160e591448fc30c4c3f0506b839a41aa776c35106aa3bb2927c017003242ba926c52508661c22100c0610a960802925c48b06f90a063048280a49312e488952478396135a922c0570685490e2ad837ea48312f4206523f8a720d1291ec05503713fae1a583551fd548ee1988d2519fa3444109829904f61d623cac79518a548e605d81b8a46f070c0965235837e07140e188d2a4671f643dc52318b56143a8b0c4b506d24584917c4db034a06a424f86d107b148b62ec85fea45701d4249837ca45301ac10752278d961b44352522583920c42911c5cb04a946ce01a91b2a44305ec2bf521f8a4e156490cc69f0b2148361118c6ea41300d40f24d09884241822a3c76903b21f8c12b85471a11480e035820c995b03942e88caca3ef09242c851e38046004c08551e18432056404644ed89c213b40f351cf8ed2094a8e6d03118ad471e2e8827b04a946c62ac820ea3070e6c19351358ab21642890c631102a1fa2885c0430a52471a381c7030f4a315a87fc4f323ed43e61da90678a5242ea830c38f064d415e03b856306fd414e00d809ca08f441c33d470980721c226d7c3a3064d02ce05991209b471ba41824d9fa20e19f26bac55706ed352602983429a8b044c373829121f20c2a69cc66902920aea693c6e30c9e442a2e7c5cf0ca2095a690c2e11c9d345e37986489a2b460484e4d0f8dea4332684c297041d07ce02681f28f77088c3dd4d0180c615248e74c8b843e322a67cc7210e21338e38990608e3f1ed438f44ef8ce213ba670c6d50b89334e10f81e2998f15642c94c978c32143a647c51903c5322e0a9904703c532262ab837a99031be42e24c7f8ac60df263ec3a120ad0e560318395011131ee37786a698e71b9c4164c6f8a9216f463d4c5780c6152462b4c67829a131a62fd2090f7d316e2a5821d2129315e1ca836298a333bc3df45ed8b92037c0e982230f761d1c3a687b50fee0cdc2f684410c4211fa627c5fd0d4d313603a807705752ca630e91828e4b039412b872503c51d663ac84e303c21d1c816876916511d6612987590ede1d340ef47958f2a3132625c72503c91e563ca826b18a11e5682980390a4a078c3a3902d0ed21e546258cd7240640c43b683310da61b340d886d7189e09ec62d825509d2139c2e385d103ea317c003804d214a315c240849f23520d941c68c6f0c9233b262dc331001207d42988c6a8f2b0cc414c8795165131162eb848b21492ca6129825109d20034101479584f6313a325c5250072)) (q (ReplayFast.packedGroup 6 0x379a99ac22326693e867d883551f414e16029923ea707207472d842d08263a7a9b8cee91c2e085479a5365a1320efa9b1c03d26014d2e1a583551f4d4d1e294832ea09b04bc8268302a68714e41e69256a65f2e441668a5aa56f4adc9974ffb9ff6108475652b78426087c6f44f4580da0ecc0524e139c263d1232cd2b71912008c84e8658a51b03fc9464f2b9dbe383410a8f2aa66b08741128eba9c27384c761821d1ba53d167a28e35042a3c12047c3a1011d35160e18d44989301946245331a6222afa3add34b0eb54cbe75e82191b9d3cc670a8ee5042a3cc2992c5211e154c8e7348e79083e39ba89ec277227a09ba97dc519200d4b8621091b2a50b147428b8f08a4df146428f85251fc1472640f82729f13472421b84211f1147267b784231ec9439e2e485eea1cb17f42fa90ae85d70b0c1754f81851a26fa7b0c2151e8d384e10b90e6989f3bdc79e82131f49178e2f18fd71fca10547e745e38bc6104c2158ffc8bc7400c20f8ff281ef178c07b4bc180c208548e44069a20201a25c6c51f03c92e262929292970f4af456b83df15952cae8e1899e80d34394034499596560fa44ca4b2b94c20f7c53642eb8266327a034c249047a01a406882ea94bf0a3c59849d7a38649bc4d447579c1a0e247c042bb85c20aea175c0d901aa016c124823d048a2e1c36586d505d6462c26d86af2602119c23f84a3096e4a8462793251c260afc3508273049e4d8c98c875713ae2c0c5cc8ab5139a2e5c5b08b2f0a8607e41478f2893af275c8ee8ab915822afc4cf80ff25f5275e52f808507d22f045dd813513ad297e1f48a528eaf1b2c26d84a314be1d5c5658ac714362b344d086e901fe4d9c94647579ec206fc3ab8b0d87d22bca3abc6e706121e143bc83e915da1d5c5584a5fa64a2e2458686e726ce0c143c2877914be2e34595854320273e641118edc971b4a144f24a5f947e297c8bb8a2a97133d840428b2b037e14045c68c9f0e661ac4374877917112cae0df86e70612327c3c4813502662cac40a808b17093d864c5901326860f3470cc35506a23d82709c6d10d961a9c13685f526c5313e36a8b870d96462c23f92a101b2136c25b846700b60bac98086af01aa092412286d105c21a9c627826d0bce17d40ee934724624a1c80b82bb00ee384c9398e1925c149ce5cc8b91149227345cb8b2f0dca03fc0dd900b851e4c5270cd013266a4cbc998927316b9384e36886cb0d4e179c9b28e1325c24dc45664e138da21b2c35385e71c2638649b88be517c6279c5ea8b410dd20a2c9914e199316402c5304e13a026262c0428e19070e384a9b2d383059a4b8495e9364a5c3404c8e192e0a707262c8099365132b0f8c52c498b931626529c0c77d0ece02ca9bfce1704463ba29bece191e6e0854775537b85860b3455753798a3e4a4a59bc2c716c1275e4eb8b5d166d4dde8c08408a6234c4451282c11485262e148898aa6eb005c01280a4a6e707e405942eb8da21b2c1754b0d97aa279c5318b4116ee2b3458680ff051607e472e53718dce4d9c1828789102a18dc31a85430c122cfa74cce99083e3a229b7c0ff02554db6374830aa6cf0a3414889bc965704d40998b2aa27b03ac08550e58d961b549b44b87a202436c2a982490b26036411e8249170e02ec2fe86cb09b61a8c9b34b37966e294c5d682810376439489e484b85220a34425536b8dd216fa9b4c5f90c854c4616682c315613c9e7c68f271c0e3d9c76c8517252708549494e4f9dde4c44727536780b64c0413b536595960b345304a398ca204cc51c50eb8c9e04d42548486947343ac33f499594720a2c4ca5363a68e098a5c6c50102c129165c682c505a229125c6ca8b05862e32508ca1105162d7a21cc38d08714d8625f83c6a6bf11ec92a404d809a07d2862c4af21894ca69949114a6bb00f4074810aa6b7070c0dd88f0a6b3154c2c7535787ca2e3a07bc0f708194d5625b86a4929b096495c82b8926300ec02e43b992620ee4148828f124924c64a688e9051624c29a9c1a509b54d460e584dca69f0b448e2534d802e009404f51df8022477a2f2c25d0bc94d2e389808893172634146898aa69339340188dbca50b2e5c5308b75167e0b0c0889284a68f1b649a2c0ef25514d0e7cc8e0b074a3daa943c145250d4d06373830680d30c74034533f8a720d22034c31f00d249e605d83d6a38b1b9c93c49c5938a0a344eb4b5d96ba4712237c46f08e211ec23b8c0c88df11bc4fe8469140932b629c8340970f13cc5c34b8985422e225c3c4f50b69140609a8133170d01a62808cac80cf01a403381b8a67b01541a2533b8aba083299cc07303714cde286840ca66b273c1ef89cca667008c0855331a65a03fc997ca4907be292a996cb9d07be2e42995c28f263d4c9e1489326a65340648cf532788f24c5a992c55d04154c8e16680ff094e4a32047c0ff095a023a8f2d1e50c714c860288122a63f1b7c0dd847901fe17a498a531d87c60fa45e6526785be499a98dc40109761272933c26124cd1f7e00f8344898706fc16887df196e4c12175c4c305d61aaa98cc4ff0a0a16d2946c1bb251a0c1a98bc0ff03860b4425787df251b1e243c6872b0e764a3298ac1110c124b6a989c1a708c1450e1309142a623051410652e7895e4b9a656c5070b6907660ec8caca61f154c2c8530d827a) (ReplayFast.packedGroup 6 0xb401e8c87196a108c62f83f686bf353c1a88d3b06b2351c1af84f319b6112c6a1925700a649d428880bb0e3e036462a8c39196a00c46288423167a321a628c5c90992132c62883f68e3f172461c84fb09f21324265814d038e06e4897802d007a321c21183f70e3e413a1afc4f319b6495c0298c3909f613e41af8931017602440e3809486bf13cc66d844b1a86495c6818d4b19e2132c2e484c908360fdc3dc87a509ea13341c08d371aa60ecc69f8f4b24060d7c2a88cf49a0700ec2798cdb0896350c2e48053099a33c41c083bb1aa616f468187ad07e2355e064893099e3035405140d381a648e204fc03b1e260f3c03684930372034c04f418182fa06046438cf11a5934de26484cb0b92106c69b923307ed34de2648671083612ca681c4fb09f2132426590310f6a0fe41ff8d3f01b63296036802a98eb00f42e484c90996088c01881e70e8e1d3c3da871307fe003406d90650119310e03380d312613016035802a96d719c425947b78056034c81a4385a7ce355c1c283810f6e14a46d883a1220631d23dbcb6b07090fe626684c90a920d7a1b0c06306c10e161c293e71aad0e161c28ca5099a00fc9d68db1188631d46028d99204e13cc6d683510b7a359c0298cdb0896362c1fc87b70f5e33561f880c900b90fe61fc841d0d5e0edc6d24c43870a329401f93ad1b62133426484cb005e409c3578dad09e6144466a835106b2088c6b38d9919b6112c6c580df180640ac1fc83ff083a13a46d28c7d07521fbc8e68d7898071d340f143f98992132c06f83f8870b36b46218db10b7a0e146014c43a7ce355c2948c03a7ce355c33ac045204d0e1633a8d79070a4f9c6ab84cd099214a466a8db10a920d7c3d190310f5e1fbc1f88c6f241a032410b822118ea340c9108d368ceb4f9c6ab86750752475a33ad3e71aae475c33a8c4306d2300a602c3591b59300e6d88da527ce355c0228dad0b7a4ccc233918d01f61b042668193033e1adc602911320fe2e8c4f886f518060a4496d4c05903e042c074849d206e1b1c36885c514da2fbc2578c04a667135492384d70d8e207c9624c43a7ce355c1d686751b62011426684c91b5a16f46218bfd22724ccc9d84c438cea36c46d685bd0992132c1b68c4320ce3072621d3e71aae36b4022831b1886409c27d93e9079e0cec015805d01b240d29f4c3511acd43e637c84d4a0cf1be44124675a7ce355c0228529075640ba1c2c3850cea35e21c2d3e71aae0e1c1c290668ceb43e433a8c74a1f34f9c6ab83a1073e419e6d890f91b4919d61c093e71aae01b433a817d1b4a0e748338db08ceb4f9c6ab80450ce93d160bd8f44a7cf0d546d653e588321c228e7c54906c920ce2d3883322dd1d6613d81df0eb21d1c27491cea7c712dc8c653e185fa184c36d503d88f640f2955c47b255531fe03b8c7ea7bf184432153dd8df2169c26d81a907b54f6e00b80250141459e30c8462855b0ab48b351578266455c88a45db8bbe176c36d53d98c2a1b6c2ef8464a7af06ec0de88dca7ab406415153d38dbe194488a90190cf94f462ea85d30db54f3e0de82d300fa05829e6c65f05794f2e32784a50cf149560e29173859e0c2214fd173053d347e15c80f90cd2198c2034b6f9a3e06e21e5c0ff08da04b41e58446964f183c306850e926b0714145914b24a90c0e4e48467126a1bd423e8b7316e2044c181828b164e184c32185e70bf22de437181c5155e0b3c18487890f0e1cac404812b01fe28fc0e58b6f07de2dd25b7c6e305fa2dbc36d864d105e19f29e4c55924514f1e37b93c2a6f71bcc74b860d0be2190a3d0c3950f42315a181c11327821cac3c481c506052dbe2d383e516dd0c0e18583030dc62de486d937b147d4f1608986070dce0c2c3c4872b0f9a205491b9189084618d295ac11308e64ad29d5c24d018a16cc9d553c385ca48929e0c1c1025d4efe37586a4a4b3071c92c86a303094ef622c8057068d4ee627e850527714eee084809b03154ee6206801d06894ede2ab837ea76b0d0465693b38a761b6a9d8d3af06fe13d42ab9027078d4ebe1e183bf275b14a481353ab9e964ea684c8238a74f15b42f1405580aa0d0a9d2d18d04994e8e0e28308a08b00d40f2904502013f6e7ed841d1f9943860e290e101951fce29387f30b214e862eb84069ff73fec7f1539f8982491a3efc5030fbd4e7605e824ca73719440c853998bb2098a9cbc4f309fa16429cac21b1dd149de93b830aa72706f4169807d251d45d62af83768ef70b9c8384191858207e4374859f0ef608bc0c8819722e91dee3b287350ef61e14151818f217d4e4637a84dc9c5b0c74716538f94962d8c1658ba69c3338647b5834b1ee933c628d8cf0a50b14949424b6582fa2d9215dc65f05754d6e0e0935aa563197495852f58c2e4bd2140c28f0501450e3349142a4cf198c933538d8c3a4a82202c11b080945b6171916c8bdb108c2f6528180a64a029c5c6a30d3a09da9c4c3a1070e380a716c5390a1d3876716839907420e1c70e537da6fa0e641d08dfea6fb3db41cd8e0c9d73088c75c4bc180622f0282dcdc726f937a61d8905a9b9b3734111821d1d7937366f482171b9d371e6e38dcca70f156c1bb4fc7956a4dec50d4f619e123d8471e4e2d9c5a0e241cd8fc69c5b38941c18e2c9b8f089410d82211b8d373699a8dcd042e)))) (q (q (ReplayFast.packedGroup 6 0x34c61f831f000e13ac01e811f03720f3c1e8846527b2325a04fcc9d20a20e6c1a58c6d1ac6114c04f4575870a034c1d887a3096a3dc42ba839b18d91e8e06987a30bdb0ea46a744eb802e00a408543b181a6001c1c2855707620dbc1b984eb0aea0e642f647a381a6001c2f6c32b1a9d15d626684b708fa2f145e685e917950ec62ab83b109d7034c6d443b1870a13ac2ad855f000e0cac1d844eb899a13241b5847d097e2fb41f8cbff0bd230021d8c0d3070a13242678c3f1a9e1b6c1cc844d17a2060620f8d8482f30ea419541438732353a069c38501a616f41aa8b8d0bda15d44028c3902860e041c383a11a7e315406a818108a205e42af855b099e1b6a0bcc4531872499478983cf092606e40bc80a2830334fc03681811a8615941d892651e260f3426584cf09722cf42e28c870846302a1d8c4fd0ab60ec41b983490972477a1d8c4c90996340c60e41818896122c9258505080d050e40285750bda2e341c280d306aa1324265814318aa13ac69f83f10f5a1ec43da87f70762350c2e4835f07fe060421180db25ee321a1d8c44b07610fc62de84cd07e1151e029893089d716f426683f90f461ebc1f8c3f100a6355a0a1c80501a60d540a18d3f07f240c43f7920d1969050e40285ed171a0e140698355196a0d542758c8718ea050a275c4eb00a616f426687bb0e9e1ecc66a44eb84460d542de8515002600f464387bb0e8e1d2c8368c7d0af2138427284e909d633d43398d2d21320a9468380dd0a8d15d640285ed171a0e1406983550b7a159428a84cb1a960e7469b86711a8615d42258d3f19ce4d0c27f8c5f18ba2f7c5ed86ff8dde17122f6c355000e0d441978d3a8763132426583b109162f62069c80501a60d546a940d3900a1bfc1c28b8d0bda0eec1aa8d4b06a234ec601814306a234ec0698cb49807106c0a1c1431a8517b640286ff07020e14601835518aa34fc1b085ed0f5531861a88d3a98070d541c286ff100a2e346018c5506a234ec62e8d4306be1efc2f6c7510bda32d262ec4c90996112c6a483691811300e1d783551a9610d420d8c871a860d4469d91a909fe339a5c6c80506b20d546a34805800e0cba3f8c6f509a915462ab850e86cf170436d4065899a1324032855106cd1f762ca87db8dde462a3d3c5a720f51e7606a92168dff001c1c284c909960d541a88359065634ec6a38053196a050c6a185c901a6106c2118d4b190e00f402e80c90dfe042c0a6817d02fe315469680310bda087c3a3874f0f6a1c4c1ff800d010d1bfe01e85c90992132c06d802307fe1efc3a885ed0dfe31520a1c0531872339c22584ff1a92101c84e8143002a03c402e81cf2471034e069835f0f7e1d44029805d0bda035462a45ed8a2a00c40f240d386be1efc3a8803d190e36b465a4007870a13cc0698529000e36a41a883591aca36546738d87229a14a46688da90a220e042f68da1076e0ea46388d7700620d8467787aa8bdb172420d835f0f6a20149088d28800f14a427b84f50a2213cc26485ed199a001c6c8834f1ac6495c8a687a707520da46ce8671084e30541fbc6ef09a9001e003914c862b112c6b140078bda333429484f709ea144426684cb07021e9c1d683a918da367411180311a6e19c46c281e70e8e1d3c3a5879d0e261f7483683f70afa138421a84e507de327404491a9000e0c546b147a7870235cc2a483f90f561e9c818875120561f6c3f78d671a6a1fc46c28b8d1b3a0f0c33883f7207210d410b8c9d19fe42948639228971b0edc0f38c6c8fe3132426585c906be0ffc21180e5193a099468945ed8a221324265835106b216f43f88c610b9200fc6d286af07022e346b78cbd1ab235b402983b718ba088c01885ed1806323481583ff00ba036c064810b029a4a425c6c5c90992132c1fc85750f561e9c339875120560d7c1ff8423000a036c5c68cc9196247c463c4c618b7a13d428884f3192a45341c08c6119720fe42ba90310ce21fbc637920d076e31646738c64997335b46738d588aeb15241fc90250ae931be6af8d8f19b531861c085bd1ad2356c2a483f924ae40c47a587ef241a31bc2ba8c61042e19c41db920319f51fc61ac83511b62362c8a684f3192a13dc28883a90fe1325665c8cc519ce33023f8c3810b7a325492b83690fe2172c66d8d8f1e8a35f407b8d0c992b31646af84ed844619c427647f199b6363c7a28c651afa088c01890a5180632543fb87f09e8b19c42de844b18c2088c2764d8f9b02112c6c74d8b9b620d4427d84f90a2213cc26484cb0b9200fc6d286af075231a46648d5f044600c4029925718060db48158d8b005536c61d691029b5b00d43824da5873a34da6ccc6f30b89362e06d83fe9af300740854d67844240ca681c4cf0b89317e20d84351a8646a46434c5180823d12621c3b300da0282069c0d307092dae2658bce967b0104909810a8f6f00f440f4361899a13241b0471f8b96094a1fbc4c916d50d7e26484cb0b920fda069c4fb09f213d428884f30992132c1af835506a60d2c61f8d911ac6495c93a805319b6112c6c2841f0b920fdc81587970e3e02ec069832720a200b40198c9d18da310c3db40d3987e0e041cd8397070631b46ce8d7301a6124c789471f92620174636802d23050d7e27984c90996353c1a883591a76351c0298cdb0896350c2e4835f00ba) (q (ReplayFast.packedGroup 6 0xfc40af414386560c5204fc09f099a132c0ae818106b6050c5f59161179e0fa42f687a718150d6e39684cd09962fec8b08bdf07d20fac61187a712f1050e0698007070a050c268835a828706040a186f502ba027c26684cb09b612d439b89e113da0fa41f58a030f4e238a39bc09f02ba050c37a818122fa136c25a879f08ce1e5c39b82bf06211e7e26684cb14ba29a41f483eb14f61e9c47c4797800e060425a815d013e119c26684cb0e6e0afc16582d116ce22a45cf88ab1726450c1f5923120f6251a39bc0ff0336064c0cf90c507e31cdc395812a8303050c37a815d013e1334264819b03261adc2658bf5181228047a583f1163a2f640c084c10946134425f8a79184203fc3cb8bb305a2431432d90848f2f13240c984cb06220b6c15f8b8315ca07e48ab472d8dde1e7a18acd730706353a0a1c15d013e001c1c284cd09960c5439684b5096e0cac3cb87a317d617b40a1907a8f471eec1c285e90f451eee26684cb17f2050c1f5907b12ed1e8e1c284cd09962fec1f5814320f61e8a3cbcbdd17be17a45e7472d8992132c60f83f117b212fc60485e918410fc626584c9099a2fd41f483eb183a1e9c4b9431582ba060404f831522be48ba18ac15d01a6001c1c284cd0996207a0aec0d3000e0e143cb835b18060e1400380d308ce027c23e8797062a1eec26484a3096a13041f8907b02ba17a43968a0d150a03fc3d88291048e2efa0aec4c90336064c0cf8a0b150603fc09587290cb642440ae4c03870a001c069846708fa1e5c18a87bb09921b2c83f835b09a212d41f885a70e5a309c5058a8307de03fc4be8c9d01764d8a396c0d3070a13242f48a0d18521cb41f78bbf048a25fa1f8c4cd09920fc23ddc4bf06b51e7e25b935325610c563cb80070656034c1c28d4f083e36141a583148f2f1e5c264879f0f7612d41228247171b25ac1f78c108f771e7c3dd8b7d848a091c59ec95314cf0fbc5e947bb8f2e133c3cf809f0f76001c19582f909920fa41f58a670b4e050c25b8c1094cf13241ea907b063a114419c896b10821b6c330c6610cca143a3ddc4cd178a0fac122895e8f3f1e5c23e809f08ce034c36084cd03261e7c25a84b709721eec5c68b7d173a27ac5f98b3d14cd2e36360819313be2e445eb8b3d14b52df6266809f08fa1e5c069879f096a1eec003832b097212dc23386c103260fac0a1907b128a23844b888f7167b0a449a7414381a6001c2d39359028636a23ddcbf117aa0fa41f58c170f4e25ba3cbc47d01a6001c266918d0f3e1e5c5f8916106562cf45ea479781a6119c23e918d0f3e13343cb91610f751e5e0698467231a001c1958b3d13be1e5c5c84b3d81a62df2339c5a707b1027e233809f0ce62cf48c6847d000e034c1c28b8d06b62e445ea879713bd2e3606980071b3a0e5c1cf8d4f201231b25becd9d072e353a59ec673013e2cf45b584cb07d22df486685ec96fb132c37c8c0a967b027c069800706b60e12538c4cb07d60c9447c84ad1a95201626584cd0dea43341f589608ce7027c0698007070a1334265867306d2201440fc35b17d52016402867306d2027c0698007070a133423e835b17e120163398369013e119c0698007070a13348c6835b0f772e743cb89ea8f670a2c9508b588f631b040c9819f0d6e47923cfc4670d8213240c986b7182627e45d5829124ed19ce04f918d0ce6119c0698007070a13241ad8c1313f22eac3cbc2910f2d1cb636081930d6e0a4431c8cb726d91b0e05d83da8ce7027c23e818086b7367421884351a9e19d464e418188ce034c1c284cd0992064c0cf84cb17ea060460e911327ba169c37c8a790666136c0d58a01181203fc095872d0f3e0d6c20f84311b020ec62ed84068303132c264918d1766119c06983850302307c60484c909961b040cf86b70bd2308486d8a0114f203fc148903b0c71060626484cb1a1e0fbc4b9409f88ce034c1c286c30992066c0c9819f0d6e132c251809f03020ebc25a84cf098212fc6048a791842280407f83b1183a04ac394872d0cb61ffc0af86730b7d0ec626484cb099a20945fa41818302001c19583b08f4725e42f489768bdb0fac4b443b181a60d7e6b1834b1a9d060604f84c9099606041af8bd8830306041afc491013e034c267835f079a336c29d8c3f0db50d7e61f93b48303027c26484cb07d20fac60e824912e5027e06980070762027c0c0835f06fa004c8178d4e86bf060406985ec8303034c1a58d63070a027c1d884d1030201d41be84c101a6112c3d887a306bd1ec621b841f26ba32423cbc6c10326067c35b903e87a31b541e684648303027c1d88385099a13240c0844f07a20dfc1bb8bed002601c42608437103e30c40dc43d18302112c1e881b70db20f6a1e8c09f0302113c0dc923907a2030c26785db081a005402e4181813e0ec41c284c903023c4c1bb8797083e2f441cd8c2f06961ebc62c479798761ebc1a58d5a83031e5c04f80d3070a06043d147af88a61eb61e781b88f4703ec25184670992066c0c9819f0d6e11f426084bf13f2304c5388c1502561ca4397865b1032057c95582cb169a4b5c5be47978762027c1af4575899a13245f6435f81a60e146c28c9d083e0d7c815879720a20e041cd8f1318d9027e1d880d3070a122c24987a3096a15d41ba84d1099e12e461f8d85083e0d7c8158797013e) (ReplayFast.packedGroup 6 0x1c1b0814300ca45f48b084670bce1b0435e819b0326067c35b877107b20f5c2d3844b070a060425187bf118a1014530892d87de232e12288f2918b27a44e4898f13ca0b2c2a1908b1027204c31847bf83261adc46589e91392263c4e689e505964bb488390be8ee311740038361028601948b0815d22fa119c360877107b611443df88c5119627a44c789cd095e130c9b382fd0f75232e00385e70d821af40cd8193033e1adc2028a4911930a4495148c585f2463424886da880b179c07f92db05220a3c4628b431736101482c48c5903e0afc165907116c1207e257915321891dc600391610ee10d86003806522c211740ae84b7103e1cb20a1c00700ca458422e815d22fa050c1b084b7103f136c0d290370896207a1b0c45d00ca45f40a1800722c2057423e83610946136c86681ab06be4f442ff85270b8a22ac5f283ef12b522ae1cb839d1aa50d8622e806522fa050c003916102ba0d843df881f86be0f6a3dfc451079a06321b0c45d00ca45f40a1800722c2057423e87b907b61144225836102f3149c0bc85fe86c30d843ddc6db092236741aa8d4a8f73001c3b8c15d06bd0d8600382f9187630e46208421073230c4850826b186d050e003916102ba11f423383d907ae1cb42d3844b23da0e140c084a302850576295832a82871eec04bc9e714c62fa40ae8b7680cb0fe422e8007099201940a183d907ae16ac2d3831d08960cec23e854106c2232c5058c271c5a0fa41f7852717c625f41de907f078212fc0e7809726022a0c6158aef01fe15b465045418a56409c00b850e86c313241b0884107d2231c2874361899215041aa85431a8628245f0836120fe4d8c54080ff190d150623380070bce1b042648193033e1adc6a786311b0a206421084190e5e32746ce812b007a13444f1907f26010dae2a18d34828701941fc845d000e0dac0a1853f88960aca0a1c00700ca0fe41b58142880b0744133831087f316bc19c83da8287050c1afc3cd05670d7c1aa8c60828711741ed82b305fa0fe40a18d4e87f311741ed845105fa1b6c2af833b00ca001c1aa8d4306c2136c34392d70cd50ace1ed833b08ba11f41fc83551a860acc1b0c4d1039e352c02e841d007a321a159c45d07b611441aa8c390db6157c2298065000e132426d87af19da1a1c2e28d530cd616f48bf82b31412309c5408b5718520d8498f43f99a9e11741ed8c3f028736142108419193a367401e84d10f5e40d40b5810a80cb1174032847d000e050c1fc817982f24f421fcc4c90a1a142c2d383cd184e10141f483ef17c625f41e8c36d202d050e35b819f0326132436080070bae176423385e7028605e49e885a7079a0f4459481a709b60d8496d8a0907d2150c4f183a906bd0d861b08291051e2cd45ab824507de24b20bcc5d70bb2171c26484cb066230ec61980e507fe1efc61a8771238d050e26480070bae176427b846702860d8468e8421083a346c0bc8d2286c341644e1828d13aa091412388e507de28220a1c4c901fe050c148828f20b22cd49e18a348287001c2f386c10326067c35b92a280cb11747a583d90b4e001c0a185c7099222ac46288c908fa309c1aa85410a7e01948d38d3f1152152488e83f880cb001c0a1835500ca207a0a1c0070bae176427b85c70f720e040a14065800e175c2ec85050b8e0d548d38d3f1a0e01941b0838918a922ae00385d70bb214142e383e90f7216f41aa881f234e341c03283618992132c69f8d4318aa03941ff902906c1019626484cb2406442c69f8d4319ea03941ff902900c9207e8d38d528f7313242658d731a26361407283ff0f721e941fc806506c236a467f917118d91176003845d103e1b5445585d7253a1182455c6d50b56001c95d88430a56409c00b8e2c903f001c1ec83db107e0ce4421836b863e14ac813832b002e0daa2a8c31f0a4e154222ec00708ba0f641b489570656207c4bb883f09aa122c39b8cec907f4f442eb8b1c903f11744ab881f000e0e64542481f87b60cec19c83d906e60da418f8007107e207c28788ab163b174c0da8460903f005c40f919900b92a161ec836907b60cac19c831f18724f4445590a703ba33d465a8d07042e147c5428d4308ae125c36d4a858992132c2e880e507fe47043df49779aa6365420984251b0e122c6d0445d92ae117241fc48b09a91176003845d0bae1b5497885ab0b5e20fc2874957800e23e629588439086351c1ac8d4e90870d541a98d909083001c293852b0f7722a41c1cd770706354a22ec6d50f76117241fc5a70daa005c41f8381205e13548c5935109ba12dc9a681a726b2118c1e68e1c907f169c8b0881f9172462c1f7883e8803210c420881f11561b54918840108c122ae33086db07b218541b9850e91530e1c1cc8d3e903f13fc2818339103d027e0cd819309962e4c52e89e105a2437489890c4800f001c197809e903f48c41ea83db06e606cc8b3850e8f771b441e6919708c112860d783cf0941117622f845d03661b541ed47b1851e40f239bd3910c224c4a183d109060d034e148847b0f61027e04f80d30e6d1e8e168807f193d1e5e3cb897b07d2255a3cbc3eb07de2f8239bcd9106a6353a1b5c36b0a1d126e1ea83d70daa0fc60d98464870b126424d86d122b90d6e257815d81fe057218acd0103cd06060a490f482bb066c0c9819f0596))) (q (q (ReplayFast.packedGroup 6 0x119c09584c9013e4164200c40105220a344e1440193aa0a3c59a409f80ca001c04b85e7011e1bec23386c10992064c0cf86b7013e07ee95189d481a713244e58b850a86034c6c2841d1b3904ae36084c903261adc2658c211766307c20088c503f5025e03286fb0dea023c04b812a8803132426582bf05a20b1453c900d17050fc633e9107268104ae26584c9183e2ecc50088c5099613240958479181104ae003809f8bce1b040c986b71951025e03280070bae1b2c3648461034e06cc26b83d910860ea40ae408f80ca1b1c36580070bae025c1b4808f016e407424e81a509ee1b2436081930dea1be437786fb09ae4744233815d0286027c5328a61131e28fc5248a630a860a4416291c4813f027c9508467000e179c0c986b724e604ac5eb89e917d22d0c07f8291262904ae00385e70d7a066c0c986b705a204ac1f88bd5103e279a1f8c4670d82130c1c1412b96762d0499389bc813f132c5e78bdd0e522972047c065099e023a04bc3d509420f62047c3f100ca001c34984a30bae13dc28286cb03361adc26586f90df6458425c858f011e0f541ed80bb012e027c5da8bdb14f61e8c4ba409f800e179c35e81930d6e132c04f8a5d17260b4418491072115027e00384cb07da15ac2498968812f25e461183ed17bd023e8b08065000e1a4c37c86f50df60fc42eb86cb0d8e12841ec850509ee163c25c80070bae179c35e84c90336064c0cf86b70996100404b8493013e280c5da8bdb14f6308c23c82d10522023a04fc50509ee163c00385d70bce132c2de85ed025611e46a38399013e2f7a095c4cb140e264c09589e08bdb175c8108c9d1b22105c6c2449392ee36546c39021082e3282200c4cb181e30346058ba9179e27dc2b582911a510fc603280070bae1b2c36386c906be12841ec836902ba133c421435f87e20f6a1adc5270b1d01961ad80650992132c6049161179e0d7c1f48c0a86bf0d6c03284cb06be09244b4435f899601941ad84c9181245845e780c90bd90d6e4b98065000e13241af80c9080211f42499161097e2e341ad838489270d7c1f783eb080211f4003897308ce01942648bd1146a2f4c25b835b85f20d6a200c007080245843e1440192e60d7c26e83eb034e0324032800709922e345e885a7097e20fc20286330bfd0d7e032800709920d7c26e918b034e06a40d5896b11f210021afc06509920d7c4b58245070b132423e8c1313f2119c00385e70d82064c0cf86b711922eaa1afc47d22c2119c032835f12a62f54122838393be001c2f386c10326067c35b88c917210d7e003916102ba25cc25b847d00ca0fa41af8383080a17fc502838527a10e0e003916102ba12dc23e84d112da47b405d907b070a0f6c24987ae86bf0fa4003815d0b4e0d7c4b680bb070528168d1800692e7019400385e70d82064c0cf86b709aa43348c6846712e611f450288e112de23244a24a0592e6135423e8467231a019400385e70d8213240c9819f0d6e28148b08a35800e179c3608193033e1adc1f589df172223245ea4a05975627e44648c1292e7019426484cb181201948b08b6b00ca433426585ec918b13242658bb305222802454d18d0d4241c2415c0070f87057442144c3851a130a095c6bd0336064c35b84cb13a6280c168856b02564b9a3cfc81f0ee30afc838472997262f7c99389e08cb713242658a7922c2297221fc5d50bae40721adc5a727a210142ff4303829219a415c418d90561e3c184412b9b0e10846a94097983e28145db8a7d096e0c846124065800e025c8b0917d02ba04ac0328007099627844c9832507d60fa42568d4b11c6280c05d88a882570194003916102ba210c8be84cb08fe18f41598cdb09e616bc455812b14fe1e7c52e84ab079e1dc419291d11152352a095c0070c7a22ac0c6846722fa179c0c9819f099603fc09587290f860c0c251843f064a2f7c1ad8b728607067c233819301fe04ac394865b099643348c68a7117260c0c5ef84af217122ae32e84b70db61e5e0d584da86430b4440f4097899201942658a01000e179c35e819b03261adc3cb809712e643344548c1d07d22f6483f9101064122a62d385c507b2149c34e87bf875e333a04bc065000e179c35e84c90336064c35b84cb07d60fbc5ec8c1d20fe169c2e28a790b16025a3cbc065000e179c35e84c90336064c35b84cb035202ec26d897307d62f6483f84bf064329e404bcc21103e0b4c5724065800e132403281a9036e02ec04b832109ba11f426d897d07de309c2d393d119da1712319c611000e11842068015221e210a202c5270b890c8631080650352001c26d8321080a14ac0ae83a9097e476424d440585660c8603281a909ba136c3108097018602ec0db800709920f4c1e7845127a21b6c67686870bfe14ac2e2879712620f0204bc065017606dc0d480070bce1b0435e819b0326067c35b832127a2458426e917d08fa136c25b8467094633b42ff85c50c660f544208451031a025c46284050f7723cc3dcc3ef14c118ce003815d079e0aca22ec39b18e10d861858cb70c650c8636a806503660f4c23280070bae0c842d585af0a820aca0bcc4fb0a1a17fa0a1c8ab1a960e646d0406580ca1174003916108fa05741b0814307061ee41ed845102f21dc645587bb070b30e41cc8c4087070f6445488410b4e4d641c1414388ba) (ReplayFast.packedGroup 6 0x66e2e483fc832719ec35d85be825704fc0e584b9030d0286252880081371acc35883f5088e121c3e987ca80cb0bfc2d886da800f132c35b819f0326066c26484cd0d7a1b0400385e700ca04ac04d8bf50aea11f44f78bff014229ac1af8291174246343cf90710d423002050c4cd0136019426480a11742050e1729070814304ac26584c900ca133404d8bf508fa001c5ff89ef08ce179c3608193033e1adc464409b814212d48c6812b00ca001c2f386c1099a064c0cf86b7028611f404d89cf174a2e741208a4b06be03fc1478b3120b24b5c133826916c6320c1638ab68483028425a812b028611f400390db22fa04fc21f86c7093a17fc225825a813704ac0a1847d014212d48c680070482072c92490db22fa04fc21f81790d8e1b348aa849d0bfe100c227852b0a4e06e41e3809b01324e72120c12b028611f405084b5231a019400385e70d821af4266819b0326067c35b824106422fc453782b313e50c8609580a1096a119c03280070bce1b042668193033e1adc19088c913210c86095847d231a119c03280070bce1b042668193033e1adc19088c913d50c862f386c10d7a13340cd8193033e1adc15989f505a2130c25789bf1a62099c82c42b386420e1212dc52b0565092e1f78bee848304ac0a186ef014244fc0d28373089a22ac00385fd0cba4c6c396836f063e440425a918d048204ac050913f034a14fc1b94241a04e150492785b10499050e05084b5231a04ac03280070bce1af4266819b03261adc26588bf117a2fac5cf847f0dea343c83f89ed12c229a41f7832117ee2fec8729146814309041ba8065000e02840e590db22fa04fc21f86c7093e17fc27a8f71228a09ac0c240a184820dd48c6812b00ca001c2f386c1099a064c0cf86b707061bbc32e872d09b6433418f81a5093a175c12d83f102ba050c293869f0cb232242ab844d004a01b4287824b115602842d28995095a32640a98c6887e3478c1358c890d55096e52c89dd178a2e3c12d8bca870709041ba918d00ca001c2f386bd099a066c0c986b702ba0e0c0a184008707149c8f685ff0df217542eb92c686eb04ac03284cd099611f44028bc6848304ac032800702ba090423e8d490565090626680650972090452c899507d6092447a4241825612e425b8375000e1334360806502ba119c1208383245a0fc44f589f513e6273c2619059137d0fc600384b70d6e067c0c9819b099a1af436085e700ca12e40ae8241070617fc251838509264cb497282d105220fc2249c321103e0afc8a1938e870b2fcc6038ba704b70a441af424b8256119c03284cd146a257a120c12b000e1adc0c9819b099a1af42f3806502ba133c17c825b092617fc28293d10482092a12dc9dd178a1e7c5e6424b8b2e028c12d42418482092c98c4375800e132c35b81930336133435e806514d22f1c1f483eb17ee25841c2824b173d04ae003884302560dd425a882a86eb0f4429584d709aa069437a91d906e904ae421800702561adc0c9819b0992133435e806502ba2fb47bd8ba10bce12fc2608c0114d60c844f7412b899a01942648f7b1742001c2f386bd03261adc92384d513de29ac37a86f90dde2ffc5fe812b18010e0e03280070bce1af4266819b03261adc25a83830927001c29384f500ca2104932825a88bb12e4923438597f62fac2f3838488030e0c52c43d18dde12dc26a4385864227b21c1cb8f179a27741908bc486eb127436384d486e712dc81b425b84b611746a9436b89760dc21b0c03b19490d7e07f847925b5096e1d0839918a907ee34f859681a7063433d40a19a6234b42198c82812f19842a8849e811f456433e4065812e023c03280070dea1be4377916101a6133c8af837306b602840a1852b0bfd028604b806501a6133c8af837509a6119c8b086fb0dde1be437a808f0d9a1b1c00385e70d7a066c0c986b70bfe14ac05081fb0566112c05b835f0706096c5f38b9714c24c9c4f2435f97d2279c5cc8bd5148a207c531425b8a860e0c6a78d9d083236120fdc0d3000e019436386cd011e025c37a86ef0df6133c269915f06ea02842ff852b027e1ebc15940a1a2c2132c5ee8bcf03f6196c09f901d2256427468a8185002a02ec05041fb89961ca2095c29105a20d84823934081a7019437786f50255025e03286fb0dde1be40fd80970c42023c00384c902f217fc27c852b0a4e255c2678143118a0e14200905925ae096c07b826701a62eec5ca83ef077a0f444a440d389920a440698a0d14120b141b541fb80ca1bec04b80070bce1b042648193033e1adc1af84670c6a206c3c781fb03261adc1854361800e179c36081930d6e16f41b0435f80ca1bbc04b86210257023c0958006812f019437d809706be132437a8bbd14160a2c9c68b58812f019404b835f8992132c37a8c1e812f019426486f514162ef40478065000e1bd437780970257255c2ff409f839e135a04bc0650dea132437c8c270dde30ac047800708ce133c1c285ff07d20fbc98b852b0a4e2f8c4be92df1505023e03286cd0d961b2400385e70992141427b850b0a1a17642eb808f0dea1be437786fb012e119c26784d302560d7c19d8453070a027c6158c2714162ef41f483ef0f662f8c4be9317017641ec91c8a8306da44bc04a93bb065e486485e409f812e001c2f380650bb2023c37a86ef0df6)) (q (ReplayFast.packedGroup 6 0x135e26b8cf7236e318c3f0879b0ea2079c66144d78732330c10b87088987107c2188d7b0916363225dc5dd04c50a9e15382628943148c669448d8832123224ec1cf00da41ec36586d90b5e4a948c5449396ba283a246c5251b5d11a60d682b888c71b8c09a84a9193d11863af876488bb117412283ef11c1117612389fa887f0824037c06f2671105e2e5829904a51006309864887fb123420341fd8a3e07f21f0cf8926450e762d78cda8707070c8a54375873e0e74712431987360e847f043158aae0df216acfa306a23e7a120c795188d07d695681b882f7142427d859682d7375c1098df082b70efc9db83c682371294693410d87320dd205ac1cb248e137422e86c90d9a016c0ad817b02d602d4090845d248e05ec0e590db272246647bd84a30982137436e805b0d92056c8a6817f02fa1b340b580b5021a0f84852811b1062165497886c706320e0c2ff826f03ba098c0158c4d1c3a0c541fe824103ea0b547c742418482178a1fec9d726ce0b3c5f4424184824be411083fb844a372a1c1c1cb21b64e4426e91991ef6491c260805b0d92056c978845d229a05ec0bf817d0d9a05ac41880b50236128c36e810d07c2429418c85950d8e13d41c182b904d214b218cc5950d8e0fec13485ff201a13d418c937d004e2e645c8847913990fee2ca826f03ba098c0158c4d1c3a2e445cd8b97274e2ad21f0c5950a0a499c1c1831926fa0c545cd8ab505922d8218cc23d04160c6459543838b2a0f849be838313ad0f861908314870708f410583199b8e416c95b83191c250c861908acf058a2aba190c2cf05822de20bdc45d248e13040e584dd0d92016c0ad914d0d9a1b742518f7b23324e4486d817b024203540d6810d0b2a060c15f83151c3a31fc9be8321066b0e0c5954321810e384c1cc831986ae3d8218ac59506320c540fa8b9113be2f445eb81c31a4d0c5618a8b99165e2e6c5cb89cd051e15b42f484791fae0d5496e4315862a2f945f189e717d2070c2b68d26862b4d9c182878710120c544f289e90bd2461218ccab5159a2b1c4d089d7062b11e487d42d58b2a07d47ce8bd482f74bc4230846300a605ec07a9337225d02d623080b50a1a429205ad2f108c206e407680b4852b149428c8f6a8527145c99241fd8062088c18a41f5a4fe2b1a0f0c56f0ae630620bdc0d10371056e06a9247098245340e584dd0d96466422e939121b616540ad8c7f02f607d41bb84f50a0a17fc2378e1303fa4a5c0f0937c83fb2b641f08af283eb466405d83db00a60d1c27984ff0bfe11bc9be8e13252e2c340f0c62b06aa3f620bdc45d248e13040ad8c7f2332436c2ca914d03963dec9c880c908de384c7938ab5159a0a444d0415ba332491c26090db0b2a45340e584dd0d9a1b2c7bd845d272241ec70e8d49229a056c20480d12301056e0ad817f02f607840fe81f51f422f9c1678b9683fb11a423a8bdc83eb3e8498e83e3059e2e3a0adc59502f6056c0f0cac507c62b2a0bdcbd307c62f120adc32102b62f845f28bc917b60fd423a83351fcd056e2b6931c82330bf408c92a9029f184c14340e1a25e060a043cdcd1e7a3bdc10a8e24801700c40ef8747205a0804115854b0a3e1d2c83687690eda1d440ea92930af206f4370808703ea002c02583fd0e89021e273853504aa1fac07081a280131b8c36f8292800b0b6404382d50cde07144164001800232cc36681ab080200146958c53236e33cc10b8d51024e136a000c001196630e419882ef05fa0bfc17c81fd1a0a0c645468a9f0012314c02391b701f633cc14c829b045634ac135817b1aaa285429185cb037e07840ad87470e661da438580e104a90026659803103be1d1c3b6814f00120c6420b8330829f1d1c3b48cb3006247ec17c82fd06322a7c43782ff151a07f468280010662075461c82ef04aa1bf491184e309ce19542e680b10096355468c8d4d052a33cc14c814f1a5609ac6424295996600c417d9099237e34f46808d50829f1d24380874d0eee0a6c116814f052a151409286e91059053e37391f90d8a41140a7873e863316ec0fec00119660cc40ea82fb05fa0bfc17c91d3074e3504018831907f6321413291e904d2346469585c70a0a3554105852303be33cc3a3874d0fee10fc24981fd151d124e162828d0bd510fe17e82f9153e0b142f591f913350fee17e82fb23a6350465983a705f2037c8fa8d1907f6470c82287d502a633946aa43fb85fa0fec17c8a9f00021b3436b864304ce17e469582c515550fee17e82fb23a6350418c8cb306620e9c01891fb01be075417f82f903be1d1c37e81e9151e346414589988003000417d83fb05f22ab468c828b13390fee1988005074e0fec682400185f60bf454e8005074e011c0008d04800b32cc03d8223240a46fc6a84001800a0bf417d8a9d080234ac659833104d609446aa876b0eaa408c00084179afe07d2002c2fd05f62a742008d2b082e0014682441785f60bf48e982651a82037c64240059966001406e8c8504d635542918c4b0e3d10066598221042635448df8cf287fb173441643f18a3e481c0f343858516269a1c1c30113ad0dd61cd83971c750d7e06a893086430c847518fd708423fca190ce8d085a105c7e742b38a9615f2081ccf90205096e291880d21cd09060138f911f06107c2118f67217639c20cfc0df0846) (ReplayFast.packedGroup 6 0xd647e1465b99b24e8a32cc1bf026a057a32ac64f0dc619f2329c5910781192603e8c9e8c67088c77245f78c260a122f6c13d056917ae1a583551fd1178e7e083511fa9177628f8cdc88d3096414282830d9e11a22e3c2db20e114de7bd824c809b14dc02645bb9d4a10847fa458f8c861b3c353457588ce4e0a0d0c2c90341153e2b6919e85d315b479541c983920ba484f404980fe01222a6cff708423a9a2a2cff11fa6107c7ff45418b4e0f521eecd210cbe09a43544187818a0f720a7c259029d04e609c8107030d101e2ef840682cb059413b429f8ca20a7a24bc6db092e049229fc6970d161b6a29ac3af07b114ce16593288a5b39d47b584211f0d145e2fd86468a1714ec30e8cda89cf1a3487f44e39b4e0e9463544d7858a467a261c07506fd128629d861119b5127e2d3938488bb073c9c844178aa6155436d4397872e0e7c70f43a3859a23fa1c7c6f526a10e362eb840c86cb49bc9428ef70a263bd21a4c5f10bee143a18ccf030c563c1a189ce8f084e3a22177c53b0c220d2216cc1db00a60c7401d8c0485af0e846ef429d863238f418c83991c450a6e031808884573b743148ee084071bbc25f84d483ff11744e841ef8b4e4cfa0f6c6f508fa462a0f5c67903d3417c2df41d5891603da0a8c55f09220df2093c0770ac60832092c5db08190406248917481c7175c025c48b0819012609982cb02c1003e254928e80170a2c896400985fa0be419a4005800a318c661800b1b2646fc67b82150011002e661800518c6088c0044005800a00260da81b70d9a06ac0d882fd0dae0be45b78649066900168db8cf71986001400082172216364a002c323000a002c004826b008d00260048d93001646fc67b8cc3042a00140078d8d074649341358c92801f330c0048d93001646fc67b82150a4a00e40f1874f0e261d1c8188005001e0e3c62483e519bd003e34f85270f7e35aa005c0051986002c68580390a4a00246c98d2f0092003c025821f03c61d1c3b4902d00c20a641018725211213a46bd8d6b04ae175c24580db08190126661800b1a1634bc0048d9300720cc40da81b7035606c417f8c6322e233dc14c82130eb22dba007cd8d1986001401c85250da606c410f83a303c64f94926874f1af6324c38991a123c2127c66b8cf6800b330c0058d0b007214940048d93187a0cc41778d970b9601240808d2f043e12843a3874d205a1da43fb8781000a19b42f5804b0b960a6420b909503fe095c16c82d704fa09fc2a6854f0456038c0a88c72800b087c00780091b260014025d1bf19ed0016292803909421d3c3cc804b1b1a1d343c087130e8e1da4816821f0016342c2e580091b2630f419882ef00c20a6420b909503fe422412b827d04fe15342a7822b1ad6038c00283af0986319a080cd97007214940048d9305f60be48df8cf7042a078c3a78799009636343518101086e47cc64941018012364c8df8cf7042a003a025c4311b5d012666180390a4a00246c9832318c6011c0248d2f024e31446c68d6b0c9610c41c58cbe809300246c982ff22e233dc0058d0b0b9600e429282130f220a643a3874d0e4a40b43fb8d7b211235ac2ab920f195e130c8dd8d8c801f0e6c384400b80160c8c1d380091b2606d40db86cd035606c417e86d705f246fc67b8b6f0c8a085419a400ba3aa35ec19183a70a4a179c1348c93223e10841338c8b1a5d002619184d71b2e002468591d5074e09a46618d7b074a324c11184210e110026661800b205a1d1c0048cf70a3a00e410b81e28017330c0048cf7042e147401c81e30e9641b4005807b0646011c26b8d971976085c1358d2f053219dc39290891b1a35ec6228d6a8017002467b8c631986018410e8033074a152c28e8c3d066206d40db82ef035606c488c902d18b6080414d829d045a079c867874f0e2602345b7827b001500260048033236e318a004c0091a5e0bfc17d8ca71ad60e3426b8d970a3a003c8db8c631986018c112854903ce433c3a3874f20621c4c1b2808d09020b2c8d087251af5003e0048d2f05fe0bec6538d6b192646dc1c6851d18c608940318153011a1c4c3a781e31985002617f82fb194e35ac1c684d71b2e14742b2832306260cc40ea82fd236e318c019806309c6324c06e8009102e1a841e28d8d02aa10cc5158a3320c207a43c9400985fe0bec6538d6b066246dc63184e31926003c1c68c3d036a06dc17781ab036205340c28b6f04f6139c00482231985002613d80dd00c600cc1c685490a3a0c4c0ea808d0e1a1c4438a876920621f8c37e87210eee1fd4128836518ae194c2e6804b009204048ed81370b420494004882c801f0bfc17d8ca709c6324c06e91b718c635ac1c684d71b2e159419183310a6e35740f586a1102e003c0f781ed09cd003e17f82fb194e35ac0318033071a152428e831306620754007879b0f5634241b28c571af612041e493b90415139e17e82ff09822be20f5cc9318c60cc40d581b105fa0bfc1e281851b1a055451581eb1465138e26b826b1b2d135e17d82ff1986135c67b8ca7236e35ac0fe8c6289af330c01c84d7086e324c2188d8d083e35ec8ea8d0b0b961474189833103aa30f4177854b042e078c3a3874f0e961da43f1871320da14cc27192230e3e038c14e8b6518c60e948de800b0af9138e19881b5036e06ac0d8827b16dd))))) (q (q (q (ReplayFast.packedGroup 6 0x4dd40d282b70d8e44ea2f6c2e9025213ec28481db23ee416a174c791025241c40ee81db059e0b4c17485ed10bd1e46094907103ba076c459879105820b3445285ed10d11e460ee81db001e04a43c881f9114a0ad409e84ea8f2341c445981dd03b63c3c7908f2304f6225c3b588d10522214a3c0c6e32746437441b477785160a34428456f839613040bcc6f509b504a683888790ade21cc37181dd04da09bc07d884702f2070c2fb830910da1e2414581110e5604a22b7c87303ba076c2b782d1056a04f442b427f84fe1f9a0b1c1dd02c61a0407d91868ed707742fb456f8ade21ca3aac6e10ea91d96257889e86f708041bd476183ba076c15b82b50d9e4ae23accf0f1d66085c78b475583d245923a2c85d00fa20ea3a0c4b523191cfe0bd905a89d713ac13647258dc6495233cc6ed228d18969b588031b4515be1628870801f003c11e801e88c715bc43388cf08c6231a2b7c6e90ade21a44668135193d15be2b6885708c621d2266c1c526d90ba643988b305922262100c4b506fd003e00782010e8a2232100c00f040209249ed4201840215bc007817b0d4622048ce83eb10710806007888110d613ec0ed8017205e021c1928886801f08041749101049a080400784fb002e162c81393608403224433c888b0a0e21f432882e9040212f443f86e30e4a1cfc184878710121e14007886b05e213ec28481db22721d048b0888d0b2220e4441856d0eb6343c266859d1e5618944474679912219e425288868cf32244174887f0e4a1cfc100886b1a4e15b43aa4201912215bc174885b05da141c43582e910fe1c94371888b026a12a432488390e7e143401481db110e103486e82011a4e1e343c3821d04461cec4048ec102be108c179400f8e7e15bc17487590cf2003c28382ec8cf3005c01286790eb3436c04c88390e7e003c3a0d13922c222341f388828e7f0ba443f81c31091003e448888b05d221fc03d872510d6003c2b6888d2272118c42d400f85d221fc371807b0e4a003c42d8729813244e412646b1a27216422b7c2e910fe1ca442d81bf0ade1594392886b0d62093441c807d0e7e162c44886e3001e222c1f2916111051cfe358883907d62202358c56f09f6142439f82e910fe1ca442d81bf0ade159439284fb0a121ac488088910b22349c8ce84b511151ca62b784fb0a121ca486d91f68e7f09242c94729a1b615bc174824d227205ea2b7c72510d60ba40ed905b0eb215bc3a0824c8adf1d6439287291dd6076c435905b013222042b7873e8eb3076c392886b20b601ec012801710b602749ba8201220222423a8c2490139080639282e910fe1b8c23182008e531c940ed886b20b6009400b8751013a1d4439281db10d6416c9ed87290eab44e444647518e521cfe124888c8e531c94435872903b6416c17485b7049a1cfc04c874587d2220239fc2e90b6e093443f86e910d6085c03d872510b64dd40df873f1122003c100c88b0a0e080443e473f85d221fc2db824d0dd20774284866d1c9e21f439f82ea8e531c940ed886b05d23cdc3a285b70ada15bc126872911211d160ed872510d6416c0128017111a092404e8741a2724f6a392c86b05d221fc16082cf10fa1c9444846018cba1aa2179c4a90ca90ba643582e90c020bcc43d884905d2223c147875903ba13ec28481db04da091c7698f230eaa085c2c88f5c85d30bcc43d875903ba009400b86f7048a20e4174922510b6027403e8ddd1bfa09ec6fb42e9848a20e4123888d05e621ec0ee84fb004a142400b82e905ce4f1c448859110b602742b6807d1bc609ec6fd42e9848e223412284fb004a14240ed801705ce4f1c4488591013a0ba2300c88f05e621ec42482e705ca22443a0885a85e7077482c88890bee0a1414186010d921b540d381b306220bcc173889085e7223c3ac87510e8a21f432886df048e2234179875b10d50bce42484cb0e8a21f4179882710421f343f392b50b3a0ccc1ed88828eb71b842b6867a8eb30afc3a2887d03ba09bc136875511220b2c42d93c702f11d560e484ea8ea31d4442d85e703ba0b941374751829a179c0ee84eb04e5153e370854e8e8b07740ed82db056a069415b86c706211d0699588868a0f0524283473f9122221c2568729a2022202392c1dd03b60b847774201870206fc16183090f0a1de43c6873b0266032488088910ca244543588c9f221a42e410e820100c200bc3ad46b1a202224425788868d0716b411c46818d061ac4340472183f2167c82085be803f005c00f805c8caf04dc32b82a3044e1d843be42b985720ad42b092028e3f18f431f86da8d7b10cc2108f848ca71b5436586408b77183c29e45759cb620742ba85ba860b1b8c6cf8304882b10ac20a8fca8823109c21284111fa1141e0ee81db0cd20af227cc1bf037a20f218fc60b0d790c7634e859686371bcc3214019803213e4283831b063a0c7c06a927904921c7c88086528e3f13e4283831b063e164c70e88bb07c622d2010c6eb26d10066010801900b915de17881350aed1c5612c85f68e230b7c0e3809921351c363098288888f02ac3a093ce832b0fd422381951de518d6304828d0c691c061c98e088dbb063c9ea46d38dca150c3d846c583864db2360c6e705224a3235ec3f525a51ade2b2910c8cf3440404e427184b209c233bc2cb216d19be16884628cc3) (q (ReplayFast.packedGroup 6 0x14d2429c69127a1214668b86470a4e1cda06bc0eb0055033e06b80cf0371213602792ca9097423c66f4849a51209ca0bdc17b116221341478892908b0374421c27b09bd1d4e077812283bf1d4c0ef449396ba27142494841974a0a2c5a345d19c1217447ca483b8a4648223f2c3a91cd90a6e0188ce300620a6a2e8c2230ba11e9641d87a51c5608547a047a5842e088c6f544f18abe0dfa241c549062e146c2e4870720f1003628d8549062e120c2e487e509e21e94815800c820700bc0818394907f088441ec21f1c6920ee6e88efd043a3afa41cc145028200aa22dc45b229120de03a837c906b0a2c1488b40905f45948698ef2905b17a42578680817b02f411c482b81b206e240ed38d0815205e0b381b8901b203440b8e9f08623a1240bc41908363a3a406ce991d51201623c90f29007184c32148018dbe4baa047c1330ca2023a3fbc0ff08f2402a3fac76506891f8e37a93de8fc300c40178e448fab15641058127218d17460f380312371095e2e882568f8708ec104419b8046083a006d1cf001a066a3dfc64b0a4a43f495747b38022485235bc6b70b891ec626091908f5f12dc86646458daa1b2c2d785ab0f4619120cac8290f06209c3e6819486cf170c1b347ab8b06162428347a78b0a163439b47a38bf617cc283479f83861b9c953479b84c6099c69c47958e3a203a35dc22f0d7644123c9c13320d11e4632e927c8f030874786477d8dea0f641ea81a909ba11f41a34049837a12c4024477783f24e0488b47678df641fa3b0c4bd027e1d823b2c057247915ce2549392873b02ec83d839d07ad06162b981848ec71d140c24761838e20d23acc0c3005509c616f82708ea31b543658642869314e49d9401980320d2204bc019012d0d8600c836081c300640704095803202523a2c019225d1cfe00c937a8e6f0064593472980324a1a36ec0190ec51ac600c90f68bdb006491845df8032425a2b9c019229d15c600c8e968a9f0064857453580323e2a053c019014d143e00c901e823f006408f450d8032405a015c0190055141e00c850e89f3150c8cd44eba20e1a0226bc6bf0c61122625a906a88c7085c1118dda884f371410e8eb0882b3c4410a8de287fb070c82642f3838a0c2a175c2d105e50ba62138414856f02ec29a42a78bbe0ff2079c0f3054d0a4e2928292856b11f439b40bd803208a400780bc84ff0b2c51c427d8602262a116c1bb2189022e373808a83230a3c9af41378b164d82094c13722d5005e09490db002d05ee42587771129058e377911a825307742754017a0e204a41758017004a05ec04e819105d21e4400781db02c607e46f3822d10be01f441e422d801e07e43c087850e6a1de40599177222e21948b0886282c705ec0b1822d0f221d9442e419182f60ba409481db26ea1cfa0bdc27d001e04a413f81f905d2076c0bd905b1e6e06449ed427f82c608b43c8827d113612ac44f427d89f614243588129001e41c4174822903b61ca482d4163845a1e44094816304fa09fc2b68573114644e444d427f82520ba401281db04fe05ec83b905a84ff058c17484fb0a1213043588fb884fb058c1748129001e076c0fc8f3304fa3cdc0bd83b51e5a0d5479a427d83b60ba4007812903f23aec0ee8f21029a1e4428680291b8e15c40be8e5f01ba06449ed83b724823cb49708f2e8323076c09487910ae6371c2b68099049222e20b1c22d05d21e440949071001e00940ed801702c6217c42e81f90ca20644433827d0ea2371a13ec6510dc6135c36e910c82c709f411682e90f2204a4838800f03b6058c44c81f90266445c799877f0efa1de439d876710424f3c2a7883d115e0adc13f416384fa0ba43c88129001e076c86e87850f0e1cd43bc875f222e0ad40b18dc7042e4dd425a8ee682c704a4007879121ba1e143c38779222e20243c6873b045a0ba4175874502c50bae174812909f614240ed82490b22035482d42b785d204a40ed801701761e9c80d8de90e7d0ad613e822d05d204a400784fb0a12076c79980b3113a0ad479b82270b2205ec83a8744856b08b43c88129004a076c00b856d1b8e228c04e8de90f4d09f683881290f220ba4116827d001e217c432885d0c9e07e48bb813703221dfc3be877910ce1e0c3b38785091202cc3c0835d0f4e218a13ec22d05d21e440949071001e076c13e88ad11421b8c0fc932905d6088c75d427d845a0ba43c8812920e2003c327813504fa22640fc91170efe1df43bc873b0f061d9c41093cf0912153c41e835d115e1e9c13fc0b3114d09f609a82e90f2204a40ed86e3037e327c99a8d26845b09f40ee81db056e1b1c11684a3219908b60ee81db056a04f413f807b04fa08b43c886e302620adc326850705d2327c27c824908c513e688681c3108909fe2f6827d825208b43c886e303ba076c15a81a5056e1b1c326813d05d2009400b809d0f02371c3c38809105e19fa116c1dd03b60ad4098813d0ec2141c1748791025241c400782f7004a005c456889310be1324254822d107a027427c807d088e377413e8df6845b41c40ee81db056a04f442f87910a0e22b425484c90ec2224c15b864d05d204a42f687930eb20ba43c8812920e2076c1168f370ada0924457422da0e2003c174879102520bdc0ee822d049222bc370856d0cfe3d3413f88208f2707740ed82b5027a) (ReplayFast.packedGroup 6 0xdd47ee83a11c4107c629881f0957b04445a548078ada4592319c2250c6505ae6e3816a8fb31f6440341ef83de171255dd007044638fa559c85d15c629fe55c82d1143d29f683e8348915f1a4434288ae914b31fc7a548a387ae1b0c2d5922a90f74d14015480da62221ec9984701849229f42ca453d8f56169429e44019146203421a88a487271bd4200438b87261c0453f838b1c052abe29384170d0a1642556c55f06ed2a7e2af837c953b12d4687455f8ab6157a204c48b0811212e2a5884a951f0d2c7484a859a92336c2d7907a95071c340794a7f872637fa53cc03914f121be375886e915f0bf44574a7d80d214fa0a8c1510db529ee24593a0917f09dc45f8272933b00cc4ce4a79806200d46dd4073827a01ca53bc9a715ce11b456f4141802e01dc0a0909894e3329c1e04a6f824e0f02100c201078d29ae20c8ff494d314649484141828200aa520ca4114ee0b145264a5389ee1642525c5ed07b509fe0dd80ff095e09fa447d349005e374a3fbc1bb0fed1e7e148879e832b12940ca4577837e15da070c01701c111ae0e1846a879706ec1e5442f885e223a31ac6e70c691e6e2ec879a89f31b9427c437b8ac60dea3d7c6ef0f5d1eae3d58249003d291e27b840c948b161c2c08249003e141a223c1bd088d196e0de865a83d71b840f5481f8376207a2bbc4c90aed11ae23593c48283050468f43cb82260f2a324c2cd0c911b0623c86c087bb0b841ee43f184460fc251ec2cb27a528e61659156946b4bf415e48c78a9e14f22bdc9f7158110a61c0857a884b10944634313946a10a41894a359fa63f6421a8e86840308041e048c78856231a1bdc07706f503ce13980f304ed229620e88a51fa1283e141828903ba186a504d30b0d612816148828d138d21e643c8f5a940727fc1458b52872b0e54893907893f306fc183c6e3060d0e5e394807284230e5c718839b1fa501ce0398210914742ac45190b5101915c62c386ed0ae2029c891489f913e1b6a002c00513f1280613982e104c527e639b80950d0a1b6a4f6c9ed133d20e641c8ae093ef289c1688af685870b0c5594805837620124faca2105a22baa4f7c107021200aa4f6c9ab05a2261a41cc9a901fe289a3a2c745107110f655d899f1572286455e81bb01fe0fd421e45a38b4616943d187508a1f02dc20588ba892b428c57041ad869222c20c4c0170312062c01e8744828b13fc0a284950056050483e4079835a01e428749eb804601d433049d78e8a07d24e8c2c1059a28fa120c5270bfd051e1208046828b051c0a2866a93973cc44e58ded0426374a4e5c219043e3b0a4e2c5270bd5270e71482151e7d1c166748704911704441fe487d886a222a42bc0f310f9198641888568bd74f442ff45e38cc217ac2f1466186a60d3c33049bf9e52382c10a8edc933b00dc6d9499b9e760854711499386a6415230cc6190a79264603c8745028a0bb24c5cf251bfe085476a497592ea08844ba82171e69105620a8eb492fb0d6470949798d92338215ec2ed04b20af24bbc217044637ba4bad3951d8905ae82d816b0432087c763483f9ba620fc70a483990720bb24b9c2231c0125a627984ff0bfd25861a887a492af4e3423f48d78696021a468c8d111ae28f41648a569297158436d483d9f6620f47824757a7121d5a4a4c21f1c19251611082231bf924be1118f6c9257088c78148f99baa0874762443f8412048c21f48f59c5e3c0410a8f4291e33cac478821d1d7123c66e582171bc9235e16082cf148d0c861908b6105922e6a468c2cd05a60b1c5b648358d1a15542cb47ed91ae1fb49b389cc8fdb20d43f648cf88463efa466c5550cd50aae03982aa91930f1c25a90568c731b9431c4667857a198c33348c788523aa2462c28f169922fe12c82ec917b18743584641a0de10fa04ac7370c8102460488094917719a493d40a59dda4b2477d406780ce0292077c141037203bc15e45098a1213ec2c841238036048a30ac349068e18542b848b98bb6427245ac36d07b1139e44684e706891eb602b87ac916738cc3158e3690071bdc40148b18eca0d1a34dc68f0d3522be30d86da915b1e8c32148ab89fe4272453c61300412296219880c9147203421b90aa91432514470828b1255227e89186190a0d227621b8e3690b7216c5e1489b80321d42333c6670a0d2266713862b1c45225e2ed8d148d371a6c36d46299c0e18a47054835906a0a3c5974895975a27ec1458b4e9127224c21984351edd224e7b484371f2d22462188e72911f10dc21a8fd2885310b421784291fbd22361a48344911739cc7cb84231f09186e30d86170a0d157e2af86da911311e49824887a1d240648b248838f4609ca091c02302451a66114800f05fe1a642c2858d0bb6141a440c455024521fe34686990db521f63a981b888b70b4c4ed405780ae116a43dca53058e2da2435c86b10f63ef43168fb090f718ac3178fb490f30d547aa42d5a6960b5243ac453037121c679283551e5121be39b864290d73d7c7ad86291ead21a620b853f0b2d15ee2bd8e1c90cf24bc145894a90cb1a9c3678020857301ac15c820890b7472c59c43a38746216a431c5350b211a9e2fc86eb0d4d217e36786c70c85217642e82cf059a29da1d1c2cf074521765d882d31499216e47882d3129d215e09181b8863b149c18e45358e6e))) (q (q (ReplayFast.packedGroup 6 0x2bc8564445879a289c36587e9143a169c51283e914360fbc4768a1f220228a42f4918b08ce150c4c3863705221faa1e6c6d90d96261c3f48a1d0b4e16bc51283ef07d223b450d81cf231607b486680bb22022a741e684671442287c2518a2914460f5c08983f5066622c422281310f961f4c77947e987ca0f8c5ef41998c0e193c1fa91890f961f343e987e903323bca50bc60709961b9450c918d0946287c83882bf23ba0b6c5148a170bd219442f0915a8fd7091450c43cd8b66169c36583cd231a433412643cd8b4e289425f8a290dc20da4511864f0752128c26483cd0b66284c17b85ab0b5e1b2c2cd8be90bc61e0c23e87eb1442182c1c88a1497d3287c1d484bf0bc628a423e8a2106ba0da4511864f226d2f8e1238a2497c309144764bdf944a09244764949929218ca5eed343078124be76a892f1bfd191632283da85af0b5c78e4b9d855a2e725edd21f0d0648625ecc53f077d085e6da8dc1042e36ca4ceca791339235e46b87a4979b47548e44385957e09241c28aa68cff1b8c33f4bcba302038a26cc4b909b120de1ea83db036620da063c04f018d1dd60c8877505012f1e2478570978715841064bbd97aa11ec4ef4a55842a3982332c66517860b4c52a4bbb90022ede35c930483c3078493f4b07a60e2afa227c44f1a292b0e5838ac2976b1e4427886a49767336c2f148cf886e233a5d7c349068d2b4656f83e315a12dbe9668276955f4bcc93685ec95173da435e8e728ccf099c33349f796de11924bbc239103a32b24a3c6cf0d8e2aba332c9f7059e0b345454499816e42641078665093108961128dd491f33d8447c89771ec117462e88eda924b249487889469753085c6f9419d833a032a5d3c2171e592e9695b8ee29207242c47689031226244499588d4974348d44c649cf9f02273a032c41d1ec9006600c873700c923ee25288fa95bb2a0453984a51511297e0e2908701950c6e39b831a90cf01c4525407980f21c321add1ed06b618fc31e8416808b011489e476b90ce239a0a2c50302890e463b58adc801b0e44006484194be2102212c467084916ee2d885ba88d70a44235448f8b5e123a5a3c6f5168d2cc63719172846f157411b40d783ba035a461c01f0492230a4c8c01b1321001637580048c2b1b2430a444785ee111a0a2c4fd02892b7630988ac801b106c00640978a4e025a445c28b11151eb636b87ac94ff3cb410a8e1093f32cc413e485d95c6287c56e8ab910ba12a44fc485d90ba29fa52fc29114bd05665cc815902ae36da0efc03103bd2e7e14481b304712e7657786da9733399c7ac81551bf92e568088f6e81c3072c07049d193a23f1a522c07f1215066e0cd86da914b229440e4315906e048c18a46018dde12dc3004237846e4ba241bc837148a0c525b7c6c916dd0e2674a83891b852e3e0db86d907b12a3e1ec83d70b5e0d1a426c84d00b9257e4b683e312bd148e1f38bca82e705cc0b488308a2b0d5454742938a460a4c77c85151de92e361f483df07d6258a5c1c75907b522d6015875911692e0629c8cda96ef1bbc86649d78212275a5b9c1a927210546267815096db05d43c04b378896102a3acc0bf0eb118661ed80bf0629123e19c8618854f0a9c59b81ad091e4dda182c2c5060929ae0e584da8763112c1d844078cba101a47bca7307de23da2a2c1531c71148e14985230a323f8a1a1c47d068510462ed8efe85d30ba4208854508622db22a2c41114d63f62209c6c916e50ba62a282e91fbe104c7fc4b738d9e1b5444f4b6f8d9e1b5436b889e906f155c41b4b6d88363f225b5cffb21663a6c20f8e8a83371584158819b09752cde0d781b7035927464e88b371491251641f801b003a25125b4c62d0c5e38fa5b3c01521dd2d969748640830322ec0938180968f184494f445b88b62d1c4c6445b859a116a5b0c34716c222c25b1c1f90cad2d8600d814a85df0d0c177929e860f19341834b5d949a2eac2548bb092d723dc4b584a912e111d623b847513cd2d465a8828b175d2d66226849696af0f6456280c3068d2d365cd8b43051627a25a5c987051628525a0cb4111a9034e37180d2968f0b3c4cb45a38492007c2d18d98968347fc48240038e26000a44ec54b0bb9224e44e8dbc9123224c73488911cf1252e8db894b24512ce603e827d84fa28c44c6828f14a92cd6038837c80f306cc03c4b3185a60b3442d4b2b920a244414888d4948b01c40dc485390a61a141a48a44964f08fc09343218642497a58ec8110c6128065008276961b09bc8f3827689df147c2774af995f2021404088f695f3296c03e895295c3404c70543bb8776028a4e5c5b3030e03149d4461b8c360a221a0d38d0682491429d8288929345bc4e5481d8b66031411c461f8db60d2430f4781802235e2074cdd90f023b22073c81d23a5033e97b91e301d2039c067915087f70fec57089491dbd25160a5876487f72b844a283fa95ef15b437085728c5318a47074aef846a4cea575c5ed20f52b963088d1695c337f476982231eb92b162f683d4884b10941894a7d843e38f2495ce3312564002529d37f1f7529061ac83531c463bd41118fe09337386c10a8f3886970d441a5899a9193141452947bd958a29043de8bb0907f29f41a3483d9f420d4c8074633907a18cc41f437591920f02086c10d06e92b165c08a4086eb) (ReplayFast.packedGroup 6 0x2cf42658acf16f22c3c532895d0f262f9a265c6e1159625645858a6113ca2dd40e081f901fe28e2261c4cb0f9a13843e884c3179e4afc59d44e1934227944d789e906a62722265c719104e19f45678a65101e2572261c7d10e561f342618a5d257e28ca261d3d726dd112626584491282245c4aa892712b20bc426144cb89961ba43718be689972e5c3708b9a889311245cb8b0317262cbc17b84c288930bc422489e513c226bc4de84c38996182c2cf87cf21e1112649a83ef167d1106279832f0781107e8b18182882704d408b844687ff458c13b43d78dde14fc26d41ef8df207ba1d5c5af20f60f647a581a90756424c29b43ab8b5e0f5419c847e873f104c76e43898076035462140dba59e036c20f8dc281b70f5c064839f1d5e01ec06d83891d5a395428c8ca32526399406880d903b615641a883591d263a94542823d072e21d21cfc0db1d2a39540188ead0a32088c6808c8e81b700fc22483ab1d5e036c75483a90d5d036e75685bd1caa088c1cf803f03ce0d441f887470e963a4c274854b0f6a41b40298e6509c20d640ed80771d4a00ac06d832f09e6336c67384411d3e0ffc25283368893092422483d71d1d11261aa8eac883f03541ebcead0e1e0d44749437183561372193c249003e2f1a164d05700d60efa02ac81d00aa25da0c4c589118e1eaa08ec11d050505fe0bf8b951f2d05fe0bf8f85083e3da20bfd01108363d920bec6cd0f2d05a60b480d5235505a612491ad03561b3412484db02fa0eea082cd711b4d017e082805f229a02640e3832f09f613cc0b4805324ae49d436e818924720ea45c74169a29a026419784f5007a4eb42609303228a464c1e186cb0d86130a02fc105229a0cbc27d84f709e600f49d691a702fe4334687906b0d8e1b2c366847f0132071c01e8169106208f40bf83c3029a09240648381020e0994093850d116a416402f83710fea429419388f10ba20b2456883d714d2104a1ebce050836383a193c33512c223e2082d14d007a486c02e810b020a05cc89c91aa820b469c19784f7243600f4085805d00a2013c92e84fb039645fc2248b0d0c26255a01bc433006e04148418326846f0f5411b83d6839b1bc40e645218a4217ba0e6c1cd0621189e4eb92fe8757155c1d545798a961c1c2bc44c7837606fc4cf41dd83ba335c03b887a88270d4476b42c99e52382c76e93791f310256003856d0dca167c1648651012a189c39043538b3e15b40d040958ca21b942f087f9104216fc315867a80df048c0374085822606ec25382f301fe430a025c6f90492007c02580850b0e1a742c08094810b012c04291b521fe1be426e81a926a2131c24586730e35021687f82b5236a2eca025c2490df24d441dd846f09ba06a47bd84131b1243fc8da824125f2178c38d849f00a6486c1ec805d009600f48258575177a2be43a4862906a602123a4c3eb12dd1c6e92b85e2882711bc37c84dd0356092400f85870b021a2c20983668c3318646ba470f807e482a1d5c5290756164a272c50b05090b2e068882a8567079c1f8874909ca47ba046c0610e361c3c8368c5b011a0b2c159438584920e123e5c89f175d032e0e280ca8f5325041f78b968e8717e423f444f889e06e2359c341165107260e4824c84fb2914563408584fa0cd43f68085113116a653a8c1b15ee304a2cdc2db0295159e10a8f28845708ac317862d1e1511ce84e82e8889304243588b0c888b272c12643cd82ca46c21b1c6ad055a4efa17ec1bf07d60f945a18b4922c22d6c5558135059a01f417e878d27461b9c5af89c716a62d1c23b84a716aa044c04d42fda2c22d6c09a873b02c2129c5a942f3826a3df20f5c5a9261d02be4c381eb11da091405741eb815e0fbc5f140af888a179c0f58a21022602bc50c8473144e159c47682fd06c60f349e087270e561f243c4844924d60bcc1998a1d07d61b8c1ed8a1b145206a489f436385fa07ac51084450bce11cc513856711da1acc17987890e560d8c0e190de85fb07ac51084450bce11cc513856711da1bd40578b4b05fa4f849e885f907ca28741f783eb144a286c2fb882522c2096483e87aa88e7070c2398607052232aa2b3c445049228940f585f9015e159c5a5861324a215a41f18a1c8ad31bd49f082fd20f643343618491107e11a415485f68acf07ac51084710492289437484cd83860c2c3c4872b21bd11160f58a21099a289c50f8445142611ac50c8247144a167c50b44cd899a23b41248a250dea02bc32183e3143a128436144cd8dea02bc1f583ef1436289432185c50c1a183c3d54445847a08ec50c82ff015e11141488b4b144e184c37a85f70db62e7c12c856124ba083a222c1eb144211c411e88ed0476286408993c10e561e24266823f14490f360f58a2106c711b450f41eb83d6289c057847d0c221bd49c881ab211a1b6a0f5c363145207ac50f436386c628941f783e911da440450d4363815e092447683eb0cf2286a0f5c1eb14321b9c0e1829106161e2440a847b0bd218d49c68a1483d7091c51283ef17c102be1e68a270db21b2c2cd885910aa001c3f48a1d0b4e16cc5128a1307de0fa4372854305ee23b450d81cf23164334880847f096a119c50f84a31452288c2f4864f224207ac30286090c06159c2b48a150e8604843d492390262111440c88110f061cd486a8c4906c6)) (q (ReplayFast.packedGroup 6 0x4541d080d51b71045618d819d1d02035473f8db90a2616f48d38e4701b60454159419da68e0c6a08ac62b1ccd018e86e878710121e343c1873b0f0a1b8c0df82f10992349c327865921ae43ac1758823005e0c5c03190790b92037c1ca87ef20621ed462b8337015a15dc22181150fce1bf42d0888483071cbc38e819d278105f61f2824a820712a43278135037e1e343c3873b0f06202432c816121aa121c33f80df0ada040a0b4caf904fa02ba0acc22b06323b620a3c1471666270414681fe828f2d444fe410580021a741ad400180020cbc27981b70db205f48a683a907b2495c8d386d70d9a46bc01f8105036a0dc423f8bcd08c904160be800109824532046c383246d022618b80630e05018642089cf13e501360ac935b1741011e02991628013149401981e3074a1d2c8368545252500060a38001008e05a46354001811a051c6658105193634940008da7044609ac8d280088003051c19881051936349404682651a2209ec0008ccb0c961d1c3b6804d1ac2014c3a78713006606d40d582ff082633f40308215073602240649162820b051c0468ccb000206d417d81ab05fe0be4082841319fa018410a839b249a077c6cd814d06590416000803300f6051c0468ccb187e0afc19884e31b4e0414111928b1b56099c68880dd23fa177492690d10e8e1b843b485cf1a4a422c13d882109be0954128859f0b9a1782046c08d237e060c0a38d24830747d4046800105f606ac0d882f9028e34cc67e8ccb042600e40f187470e9e1da43cc825323aa360c1d3848d00f600246cd91a504d21a7464d818308421ef2129ccfd0662344491d827b053213a4129414786aa0002046c00106aa000417d82ff05f234cc6d381050a3a332c01c822103c61d2c83685491ace15f46d5866d028e0c8403d808d14e233f22a4cda70002138c1d285488a9f486c0854147828e15260b480468a8b0e941f790728a6f149c428854f0e3d145e2259200820f00a400e81070ec5086e10d8c4e82af145c0ab81551c2d145e2a28fb68a07044c55e44e1837e31da217c313085e10942198ffe860731fc1819098899725ac47f84a712fd086e10d8221174d086e75e821b1dc511860598461044d131e19784f319cd131628380a7082e1aaa179c4a705e503be17d80ee8987185c2f242c98dde0b2222dc323133901ce12480728083010404e845582e205a440b444980262642220c5ed16ad10f636b8614883f2d6445c4091838e02421cbc1db072d0efe3768852819f05a4067437d835e228a1bbc45b13d90b8e29388ae817f169c37c83d507b64f740d481b7017e424c2ed8a9f089a33aa164c65d26a908361be886706ed05660dd81bd037e236a039c07302b244049cb918b013e46d436582b70e3505663ee8073847a01ca0a9d3c926c901ce03983bf0ab208348f181652221024e0ac8b991c12054c73940738ab2076c0e38093237e08f48b88073041a444497492590372004c00d84c505c645b484d870104b211543134093847a107c9d6843d0b2a45bc2608093059110f625c87d4883f004c8b744138ab246fc5b243bf8a4e156466380d5226a1a7411e820d024e004c9d743aba5a241c200cc6eb003221ba1d1c3a3174a0d5410c43a387464adc109821f06aa37ba1d1d37106aa29fa1a9c6e106a508666ea8ec504324dc21c3c5530b690cce2b38edc86570b942cd41ef8a2e409a0e4c2bf03162aca08bc549070e315c3d0903107de418a054c4f3065e07bc0e485af07b202fc1ea853b20f62e3c27e84f30152045a18dce7b05fb0d5473f4117a2d2164c5ec859081530eac0f781c90aca16bc1ec80bf036606a405483d5067214ec19e833320f62e3c7a5850309fa13cc2e183671066193430d88510636119c2f38853065645a41df84a3054e458c123844904ce0bf408b916113da107a08bc5af171e41ec1ea8333067a0ce41ec80a9017e0eac0f781c90b863d2c419853b06ce193427e84f30366140c30d831b10a2119c429832b22d20efc25181a9054e458c123844904ce0bf42f38565000e4584251845b022d0bf68b485e70aca4d6c90d879b05fa02bc20992b715660d5447a84211b7e295472842fd85fa2acc07f8441087a4adc1d1835500fa36fa220c2cd13ea0b440428af085fb4d6c2b2887908820a2c17e4449875616bc1ea8339067a3d2c5c7907b07b206a405f81ef039214ec1b3864d09fa13cc0d985030c360c6c42884670b86214c1959169077e128c1539163048e179c2b280a9066609b415f82ed0302001c08b935b0826110444582fda21a0bf44994441887a11043408bb9177e02145d84441904e20a43e6871d101e2492209c4131462293452b8a4f14a21a0430581948827222c8868a3a822f107c08b8997131a48d435b4117822e236c4e989bb13aa276c20989ac822f0bc491a910d141a281c4e389ff026a0bcc08b9042883f02bc21e89ab098e4432195cb8f03de16bc1d583d50b86140c27984fd0636214c2cb41c98b5e0f5419e907b03de0f6405f81a9035e14ec5c78f4b09e607242e1836720fe41dc41a841e839313f427981c90b2107be2d783d5067a41ec49884f30b5e41ec1ea833d07b206a4220832b1c3a13f40d985030c360eac05483390a762e3c7a5833327221bd40f784670db6190c26d864d0bce128c343844920e20b6c9e182bf0986) (ReplayFast.packedGroup 6 0x9340fb881c832326842b68005045627341698191221a349c4f186e321ba1e1c404919f1392052434085e70c9a073c4ef85e913ce1bd40f681ad0ea21b0c1f189dc832312bc4ef4119849e0a82002c1911492263c002811914ba11ac52d411982324e3451941919196091c3dc4119931e0014147811914c211ec30485430c72206c3c786c514921b4c4654119800a044417a824911e606440e087750e4e093c39a81190d6a1b9c36f8a4914ca090c51580af015608bc2a381f703f204c49e68a3e8233001412488f308f624d41238a48817f1cfc2c0858709fe14dc437400594c6046412488f3000a0f9452c4005800a1bd44309093035219cc412855710a1001612488f307ca29642d380050dea209405f863d080a0c842cb40bf8dea0924479847d07ca296441290e30312169c52d80050b6e218414c833d0a220dc4203834727ba3fac05280bf22c6396453c8b6b07c2110629885ce880f004400e8cdb17050dc61ec80c30ef90cf641288610b2e14142ab84408533092447983e514b243fc4124005849223cc37a8861000a11f452d83e514b2169c41285810b0e438c1b8873706320cc49ee84070d0a0cf414c4005931e296c23b8861000a169c2d2865302ba1c6a002c6ff0b02161c002411994c61eec4c78a61125a29242f7828b146621844538119132917be0f68a5d131e29844968a4903861b143c4872b022611c409741938dc21ff441381928b6b16342c285b48bd7013c02884e28bcb469c32344e9a4ba0c4c8b1804f008111d623a8bbc883b1d34274905c84b709cc16f831682ef00d40bb419f8836107406d417790761d3c39187470f6a096c0cf84a9209d05b692e803b126205b40bb82f8874b0e9438445e1a50224c22efc06b22d11746043835511f1130e22884c283331b0c2e8400f8452003c2ef4007800e0662223c007088d068e00381a28a8f001c385448b800e1f9a217c6950d120b0a212c3350ead0c4e0289162817f122c05f8d74833b1094189842f033a3a820fdc52703f50626124801f0bc206242f885810a6f1a1429b41898492007c0c488510b060e3c05141898bc2149c2f286f30c7a0c842cb8249003e178431e8547031117962f0863d0bab175419845e190be0924198860d0c1e1eac90b45078a4e1a442c283370a0d1776987832d0fe5115634e832d04810e66028804f08a90b5e1cc82d68bb71bd498145d1a2f209322e7c62b0e0917362f387e280c7168448d806307ca2c42031c5cd162e091c58285a70b42246c54985d10bb62c6c03185ce8ba30b3c16685d080c72c1458b85a112360e0489c9161145a2c5433784a900fa018a2edc5a1123619e42e745d19636436c51645cf87d62c222e6c5a107de246a2d0c23d0b411726552828b134916d644d83708b432a4c2da85a104922c5c37489b30386172485f8787101217345848d0f153a44042518b15100e2c6a2e6c24907d22c5a2e4c5a1059e2c6c1668a2d0b6a168415f82c115fe219432f807322f5121e161865d090d16d64d98b1908f6092458b85430b420a442da8afb12ae3e322dac249162e26cc23d85430f3e1686122823d1609166e9c6814681f303e41974593866a2ce41dc457d842e08741118e428a573a8c6de82231c9913c6854802088cb440400f87a700410cee19d824c854304cc150433b8b6208e2194c17d12bd03e62c684bf0a5642a41949101003e03e492e86b0824b2e7c12640f98b1a12fc29586ef0d4a197c86d857d244e42a43c8832909ee13cc880801f09aa136c0d281a70352008423f80f916ce280207cc3c3243a04941ed83b1067603e445a412589e2006c0118345024a11922bed0db22021e048b145778152336c2a044c58d3e139a1ccc39b0732378a000c001098914de00085368ae30004313456780024bfa037c00100dd157e00089ea87af00041eb432780020c9a0b9c00102e5154e00087ca85970004165454980022e722a2c001106d14fe0008bae8a6b00045e544e78002271221fc001087d0c560008314833700040cd42a780020a9a208c0010821138e0008b6c82a300040a843b180020ec20bac00102e9107e000841e89bf00044a243bf80020efa264c00116c1130e000861e8977000454f40918002024224bc001128d1236000855e890f0004556444f800215c2221c00110fd10b6000889e885700043204417800217aa209c00110ad10260008660835b00040d643a780021a6a033c00100cd0e5600084e6870700044464371800214d21b3c00110c50d6e0008868869300043b2433780020d220c2c00103090cc60008366865b000438f43218002105a18dc001092d049600081248633000429f41f5800207d218bc00109750bfe00085da85fb00049e842fb80024ed217cc00110610bae00090348587000436d41b9800206e2159c001112d0a668b18400851b0004227427d982230645d6866f14e50676219819c84ab26a42a189a684a72344129411983da184c37a81cf24a202ec2b48a8f0232433436885ab0b5e49b420487a3098617b2005c1c30015058e69c8163228a094e05782c3158509460dd92b28497093c8c3423785224d02115c1bf1399077e2fa85fd0a0d06de1f783e312a100de06e8036836b10ac21680da8363199c17641aba2f2049c11b41159cfe0bf473d811506a21c3c73e419d8862036a08ac19d1d02)))) (q (q (q (ReplayFast.packedGroup 6 0x1c42af408588da0212154c21d10950a6637a82ee836b06d4449417f8fda05fa141c0ad17dd09d612c828284570bb4154827282e705cc3c041eb83d602f20f4c7f30482174c2ea419383263a9c74584191d35064e7ed84330a99064634e88c9092e11520c7c3d90da243620afc45911564ef208cc2fd0aa1022e86e82d1226208b2035c06b13ca022c12281188117022c4f4806b13ca26842b689df0dc227340c882cf02be279c23a85e90a86064c40a86310d721afc0f4867a82bf072c04589e913420b3c03589e50ada277c37086f509b613748be84a308fa278c4f083f50253349c0c7882e8117022c2518b7700d604644f2408b80d62794045811987de2372045d0db000a022c09a87af13c5022e4d08129139a01ac4f290db000a43043c6873b059a08ac377815f01f6022c233918a811701a44d08129139a01ac4f290db000a43043c287790f12205416686ef05ba0a645bb81ed13ce022c4de861d05860e9c326865f04ea04644e4429980d227844d08129139a01ac4f290db000a43043c687830f121f3437789df23161ebc23f89e305320bcc4de864d27c10b7686d8005134204a44e6806b13ca43043c488150bf2279c2f3847509f2022c4f0938d137904a603589a1048a23744f29071057e0b7411d89c9135e04a49f189e285d706b438b406b848e092446e82eb13ba08fc4d780ab20ce438c4d08833139a01ac4f386e706da485c1d182bf21c10db617589dd20ce438c4d0823f1066159412488dd139a071403d807d0746001415f911321b6492425189e91a4e278a175c24907ca237206bc5e901ad01ae12488dd00d60f944ee406ba0ce08fc0354293a52a4372035c24911ba0a4c1f289dd031226bc05582471066268403582bf1342273412488dd07ca27742d3884f017e2d1c4f490ff0aee1b8c66d861921c2492403e80048527092446e83e513ba062487185b7109e0d541a88833134200b405f8b471316362487f85770aa2336c7e282931e32110477642b9956a2b345648ac708d626820e6c1cd228100ae01d85df24420e6401541cd839a2dda143d39704a6495c16a4217861242fc10b408f8dbe17a40474225969e12bc51b42198d9e0994143402d843200b411282b88187030c1e780a9068d0ae615c80c322c50ae600f80470c89089622e802d85720864016822500a6128401082eb0dea190a175c0bb0c7e17cc2fd826b002e17b4575848d0f460fe40e785690ae1089605d82250be617ec135801714950ae6016801f00ba486c0298aaf170508963a886c28433116c0178219006a08948d3875110be00b4357902709ee11f4267907f09a24f8415c913d04e603cc17c80d108250ae622d802f043200d48d3822510be1d4426793e1005a134481384f700ba03cc17c4225844a116c0178219006a469c016832f229a13dc3a8885f07860ae423e86f5219a136c90d909d25890ae619784fb09ea1bd4866870f24ba486c5c1837e84c322fc139827708260984176422588b64d1c017421988ce116c2f2802e806b4d2401a888e805f29e46e7802f1c9106b639a8779035907be00f88c9075e2b141ea85270ea211fc24d921b081901d68ca80750371048e91584bb166a048c0dc41d38c2628220dbc1b717920f944ac418d8176494402d938d14120db45474175957e092448241719596092448341678ac2074a09ec6e70dca2afa06bc6e3031a1952035d3710432084c10f8dee8057005c2bf806b02ce05c406b802b057208cc17540f5a34e09dc01f91a7227a00fc35780f5013213a207ac03f0d5e03d426083d281eb00fc02e8225062600fc02e804f02ea03d40e581b881eb469c01f902709ee1abc1e9925d0e1e3d8c00b813d01ea2c3445e870d08fd03d609f813d007e409c27b80f508be00fc81384f5234e07bc435820f08de371c24a8fac87a7005c36e9192844b00fc9d680531f520d447dd422194a6088453e8f088443088411243a584460e92040c07f010202ba18cc1cd0d461a741ff85eb04ed073625f81cc85f7124c1f487ec839b073c3ed869d0d4618040348319039a09241e982fb08fe114430e854507430e8424942fba36a01cc35182fb01aa0e8a1e9d1b521b61a5c3458e1909060cdc66d925709a211441eb83d326c64e2a241c02713260d647b54315a4ae386217dc69d0d461d4418c86110dd61a2c9f08483039e180418a91b520f60bec70c44838d3a1a8c3a883190c221bac34593e1039a0e14351869d039e180418a907b2579009e8248027065d019654586bd00c9118e60881350c910e2e23e87b0842f1b9c3718c2c842b15f410b8e53042a398a07ac0f525dd067e0cf8ffd086a3a72049c38b0125101e332857a880b1bbc34e84d487e325ac26584af11f50f8694d83e515ad0e861f18060867b0ee41f7849285eb118c20a41d38562083a006ce45067a39a41d08e571cea14c473b85bd06a20d647358e71098e469c73780db001a0bd43ce8db6801b074c1c0800d1b6e1f8411184ef09061f94739400d876e0eb4739800d1cd90e869a38e69067b0d5473a42f59cea39dc28985bd074239143f08223191e0fc4680854b1cda39745938aca8543170c26240938126001214cc9e3063e2782121c113258508be3438693058506b609981f90d7506462db89a10ada00144e690dd0f0e1d7c169819111ba01f41f3822713ba) (ReplayFast.packedGroup 6 0x27203cc02924ba00ec04e9139242d01c628a8e8306a23a2a037c84904ed00a603c802901b20354122808501b62d1c37a90cd01de01bc080837b00e24f8446b85f70ea24e1c133816305a901be0778029048a036c37a8b47010a035406c805900b601e470e809b00de184c2fb864304d2099c16a80e104b22742077c029048a036c5a385e301b208f402c805b01a2074c04d81db087e2bbc5e18571065a059204dc08500f200a406a824911ae2e1a042c0d500f20f1c26084b500520dd488088d700520924122808b15a202bc06d83e3168e2b6c5698ad5010a268a03cc02901b2034406a824900e6016c12280db039a2d1c88085db1a1e4e5c28480e901de01e42aa809a81df073406c824901de44fc28440ef81b208f41248029070e091406d807301a216d41b3852710be2d1c2ed86f527c2026e04d82ed050d00a636192790d9600a407490cc80531b0c36a80d51c3209140d588d70052063419a8aaf10e621b4145884680531b0c36590cd0bc6386406880d90d8616bc2d58059048a03540d588d701de2d1c1be82cb02424c840fa87530052220a090c0d50356235c2f18e190d8616bc2d5824501de1b2c1c840ef92ae0cd2074c3af0632450206dce190bc6255c12483a081734e343f640a1812603a41118ba881371ca4077840881273c3405c900701260d447f64093812639040508121013645341c0832f09e613d493a80db22c603249498f4901bf08f409540db8242026c049832f09e6495c1e4927509ea45341c080a1007e036c06f900507523fbc7a592090e8e40c46248f4900ba04ae1cb82ca81bf026c09084c71ffa036c06f8e41033e05548d941219fca0d5480340b986be02860298fed06a2401a020c04f00a2006c06a80408137400c1ac90068127147c97d408f8316024a046c52705c61642045c09b15960284040c09b15962b7c192812b157e023425689a701fe02e4573846d01022a9c1c2860b001a4c5c1e591d715ea0fd49348f688103026c5658adf01020c9411e808b114e2bd2045c12b157e026c565808d15be12b44d380ff01722b9c23690dd01161e243c281330f8a1de4558843b074e0602040caf3134e2b7c05c8ae708d62afc303808d01fe11b40dd811301020f2c09683f50e5e2bb440c888927c62bd2040c9a715be02e4573846b157e026c565808d095a06ec0a6812120e2243c15f82e705b6020457a808f156104864d38291024102360468abf0257026c565824501430fac487408d95be02bc04690db15ea053c57989a705162a9c07d8ab1058a1b8c0e183090f1a1e0c05c8ae70dea02848be8aec81f70b7c234408d934e070c057809b159602e4573811303ae2bd437181bf06161e243c687870f8a1e0c4048adf14ee12ac04680fb04622ac416f812b15da193c1fa93cb08721212118c6510609075e86d80ae837f179c4d381c3015e02e457381130dc60c2c3c4878d0f9a1e0c0df8adf14ee128c25c808d15da03ec211863b063e2ac41388aa6837f053c57980af039605e20a7c0b915ce269c0a78143015d053e55f846b15bd026e05c8ae7134e044c23881d7015e06fc88086ef097e4b544878abf07ca2b5c8b084db15da2b7c0d3813501fe129c04d808d0cb6053c40641d7934e02e4573856f15e635143b38abe837f2bd44d380b915ce02bc0df8abf160e351457981d715da458454e823083af1b8c4d381bb06121e343c187890f9a02e457382f315bd06fe0eb8aed037e2b7a0ebc48922c208c20dfc9a701720214573413f897a432205cc0b9134d04861228abe817306fc0a18abf038606fc86d8af515be02e41628ab102422bcc14884790bd232ac30492d7154d04860df81cb08fa4e4205cc1bf21b62bd437181c306121e243c38815101202e4090813f15e61bd426c8aed0b9a195209fc291100211e45db4121817206fc86d8af50dc6070c184878710121e2440a846708fa2bcc1488bba817306fc86d8af50dc6070c18487850e6a1e2440a81cb10ee12942558aed159604fc8b0838b15ae2bcc14884790bd24c1431b86350d72180c3028aa701a6048428981b903ae02cc54c80b904630f8448741bf815e092c57a8231157e06fc553828b15be11dc98b41bf84962bd40578231157e43743c388090f0a1de43c6873b15be4b5c0df423184962bd40579071057e0b6c558813304622a9c128877f0e7608b456f4231815e41c416d8ab10266092c57a8651057e06ec1e78af30fc62b7c12285e704d603fc1169309121e4b9c006873304f61ad411d873504622a621e7c24b15ea02bc9958ade84a30e9c82c424b849617e43f1424b95be2bcc05780ff08f2092c553828f04a21cac3c484e10ef62afa125c12104960a22128c28f04a1092e057861d0c222a9c5798111051e1dec55f84e10f121cac4028ade837f02bc57a84af157e1b8c58381bf15620bb43288677231e19f407d824a874f093c12c918f156106061f983f503022bb20a7c29105162bcc0a78aa68103020403e8aca83c30784571856b158d021632780848733437494a90d685e70bcc35c815e86db12c494c82d122650976142825d0a790bf6144833484872b2c1f7890682ef106c0bb415f88da090a083c015020d03c6078815e805f116c0174237838608da09bc0f9026d075e0eb8578804b00942244007894a001a177c6cf08790b7612c828480e3)) (q (ReplayFast.packedGroup 6 0x2eb4392878d0e3a19b40348a7300fa06f440780cb032e01fc03d404980ae25b45d687250f1a1c7439d806914e601f433680490163032c03d4099811201a4539808b00ae25b483882db04762dfc031911701561e543bf40899832305c4fd80890ef62eb2044cc190dde022c373808909aa022c373806914e60b3402b896d27461e34148807d037a119c0c1408980d229cc02b896d094612dc231406980ae01a412690db1832015c4b6817d07d601ec8b08c110c9e01a45d689fb0ade305c148939f08fe41fc36581cb038a03148bc83f924ea45fc0dc8b7f02620b149a087850ef20a8c0fb823880d31d9c034408380ae25b437b93c7062229cc04582bf05b6203c1758b7e80d301ec02b83eb12d9015e04181ed00d227ec1228bad00ae30643718c0b08e21332041c245175a27ec60b80831a8a302a041c9fb2582015c60c8245175a1b8c0e1806906161e24395938d00162d3a034c069048a2eb2034c301026d015e4fd8245175a015c44a82910299015e37781cf00d2436c041807b07be2ddc3ed87af17de1b0c83d914d0112026424e8f130976141422887ad00ae11fc3a18a82813303a49be40898176073c01e85668107091404490db0112071c04c8083097a1d842d0808b13f62eb40e188c318322cc43c2873501622dfc9b9810702122fbc3ac8369031d02c625e87108113020c04589fb175a070c2d0822914e6440460c8b310f0a1de488b8b7f0112049c25a90c68113020c2d0808b14e6440460c8bad13f6070c59887850ef2445c5bf81490cd21e243b98d3911760af41278b4f05022a7460b408382aa44046088a73026a2eb404582cd0b4227ec0e182f71182306413e8b31073212a4041878d0f0a349c39d8735043a42c405980fd0112043c05881a282ab30440458bad098205543888b7e82ab27ec0e185a1058245dc3bc87852202176c10b4137826e2252065cbad04fa032c8b0828280ff01fc1b6414f86321aa20a6c8a7182d04de4fd85a1048a2eb40408291182e0534539813717de053c4538c18829f1ddc38a8b7e829b27ec1488c17038603ec86d8b7f18320b040fc8b310f0a1de4971824f0bed04de0408245175a184c92889fb0386168446188a7155e306459887850ef2445c5bf92d70ad104b60e280c9060222544fd8291182e093430992f50512022c2fb81b3049e09645bf82c10256229c11c8c1903ee0a7c598412ba4da003a090c3b30145046682989308203014c29f409b8dd6163a03dc07b0136254a03dcb7d172201ec563932f059e436c5eb407b96fa2e4403581c300f62f4c85f87850ef20f8c5e285a1045222dc56381010f5e01a45e8907b22ee049c5b88729057504065638b7d172201ac0e1807b17a642fc3c587ff0b42167c5eb81e127364dac5b883590a86222c5ea87151675026e533807b8492254c45b806b0382091c5c883e5178a08fc2d390671066018c2b290e301562b1c038809b17aa11d43738d45052224d45e78a5f16760ce403d81690c3a113c1d1911306622f5c15f84a3060d026e124895307ca2f1483390e300e22b1c37c823f00c602ac41985a7048e2e4445b818907460afc04d8bd721fe1b8c1b8811921c2155c3f18169068e40540e5834881c311f43f840db807e2132052d38d014a0a2423f81a702f10296309847e8137161c2c08737088502365e083ef113901e62f5916280e301e400d9179010a150408080db0b4e0f6c2ab8b3501c200a4027916300e2026c70c93dd24920c7418c80af117e03fc2e48ab880f3006c05281ab00f2023206dc01b22f2021406d85408203386400d9179010a169c1ed81b30356026c03c88d712f2366417e40e1803645e4042854101b601ac2f180290136006c8bc8e19010a169c1ed804f2436458c03881a9035e15040d590670df24f742ab8545083e0c7418c849124923fac1bb82d5057a03841f588a081c32dac1a888ce81b7419c1d793dc8037006c11f801b0052036c92e916f15de320206dc5e300523864052801b0b6e026c03c8467011a036c09b80e107ca2adc56d86e313460a4449a8ad91546168c309825c81c3006c03c8029014a02342db80db026e0e0407080af1c32026c0ba89091202244c16890dd05aa1e14176873501662f04337890d0cd228d45a040e1814a00a400d85b700f244e406dc08d25b224241ef8170811b0d2c070401b8036021604d80290499006e0148e19010a026c03c809d01b6006c2ac8235003e49748d88165011a149c24b833d003244d200dd163007a0c4c00d85eb236209d419e86f514d6153a070c9c306aa266a042ce19010a178c4ab8e19013600a419e4085810a184c2dd8b9f0d9616b41c840858052026c03c85e308ce027404283a30ed60afc1f289f1168a222c5d1409b848e01e4014823b0df641c48c682bf0946026c04e80db0aca0eac2ca907f096a0b6c07080ef07ca2ff45898a6d16f601f45b140ef9306258c48f88fd0eee24ea070c3ef07c624644b38353126d036e46b8375085206da04ed29b0115026e83882bf03a21bec03c80290356026c46b808b07d20fbc483907f227e45841e080af12262434485835d026a435c3eb873d045a235204dd18d0052178c1d5859522c207ba042c3ef07c6250c46f828b125101e603c8029242e497401d809d1c3202142b7907f067a1b2450440858052485c92e803b0ece) (ReplayFast.packedGroup 6 0x10ac81384f324ea0e7c4b98f76808f00c412281cf047a002c1ac83510b7a009c9a388f107f63ddc215812708a62a12005c5431582092412a86c50f121cac0e1854306b2002c86f8aa9271a2ba2018c23d0492032476e8e0b0072022c1f183e90062469c9a38f9b1f32146c08b92931efe049c79440399c160ccc0398ae0806700fc8d3856700dd00ae880914c802b035408c4003802a01dc0018047031600ac1108fbb1c2e0234774402b81ea3e8c03b8e170736036408a803300723ef200ac003008e00ac02580f51f4601dc70b839b002a001408a803302ae3ef4082883c805703d47d180771c2e0e6c00a80051dd23eec110802b022a055c046c1fd011a3eaa015c0770055023607a8fa300ee385c1cd8ee9000620f40388047022a00cc7de870908423ebc2258a7a802b03d47d180771c2e0e6c06c811500663ef400a8039809603d47d180771c2e0e6c774883d00e21efc21084331f5e3edc67385390321005607a8fa300ee385c1cd80d900663ef408a8ee900723eec11083c7078220f40388053074a10847d7808d0a2e112c0ea80f11e6a00540a040d98006011e07a804680ef00ec07a8003241601c2019c11501ea3e8c21b87bf1dd1000e07a8fa301b23eec28e807701aa385c1cd806b01923ba4110802b006604540f187090e9e03fc00140d99f46035470b839b0192036203bc3811f46032406a8e1700ee03660398f3517123ba203bc0d51c2e0364068807707023e8c7dd83c71dd208841d2802b022a4a2c2108fbd0a6a3eba03bcee91f4614941c080c901aa385c1e0929300e63cd2015cee91f76088470b802b1e6a002407a8fa280573c540158e171dd23eec0f387470eda147c11080311a023eac093822903e63e9c07a8077047a01e203bd0990ac601dc1e390bd060602dc59b883c808f011c038413d8aea051a09bc62b014104c68d388d6825b0afc1298377129a27e48e1410b86aa2b8200dcd490035034e06986f90096171424f807081a7453407c9139007e091c37c804b04924a0c92e921b00ca014482989790b8a0a240698aef00ae23c48d3810b120609cc00683e5049e20e455187751345034e37991ae8187012c2ca40a580964862051c25905c209b2032c04b20cd0066293804b0d3e487c9cb81b0802f101403285850d3e005c342869d0d22012c5bb93a5003211fc21684db001e069c2eb89f680cb438c038404b80964d1c038405780c20f941dc404b80ca495c02b90ff0a76014c1249163048e0cc4025812d04ed012e03292570096015c029834312d10196025824900a6169c02b82470b8608fc41980bf0c9a155409e80a3068e15dc061859709fe0e2480d83af0292053490d85e700964d1c124805322c600bc1a3852f047e015c2db856508fe0294310856f00ca034c0c981371c95034e0268063039222840698a4d157207fc5d58bb116ba04d4281844681a7034c5014065849201349a3805322c6015c03281c90261053642f847e8293486c207413d827a123c9c685c30096169c05f82470492014c8b180570aaa1b3c00f88ad09ce0ffc12d822a827b092490d40bf85861144080408f84de09cc4f782ec80af015c2d3804b0492007c05f832708fd015e025858b229a1bb4124801f00a6485c05f9163072a0bbc1c1923f06823524123868b0d0a121c225808f0802051a025c5c30096015c6a4814d0aed015e871804b014635242e185c119b615dc08084ff0a7643fc1c4908d06b60efc02b846f042201ea051c4f319b5012e11f80a3048e2b949c6813d0b12012a09ec0530492458c051938d15ca08fc123813d0097092490b90f9009649740138949066904f60518ae50b8617042c5841704ed028e029849f0146092400f82ef0885028e2e1935102c60924051815502922b9424f80530492458c09e416382aa2b942e1849f048e014c124801f0b12160c2a98417025905562e180530a7e352466d868d0aee43fc0a6c3af09a9052622b814d0292091c87f84f31a2e0cc48ec812c829b127c221414988ae0924029849f0b86091c19882ff06421eac0fd916326a208aa09ed04b21c6092490d813d0b86131412d857502d104f61238149209604f415085748293091c22b8443271a04f46c48241033a06d40258e1e827b051c24141378a321c12098c4830a2e04c44c58355137d04c60068565015e04c403280ff0946267c88689aa8263159442e412d8d8e1b3c2c5907f05da08ac3318249008e14f2089c0f921c5043e7678355268e3b2a03ac345039e12d427e807506fd04261248319272e165415b9256820f17a43e040b9839e01c49c884830172352207ec0710682037c3f681ed1a91037e03883151a9213f422980df11e2092495e808081db08142a440e980d603fc00240e58dd204f456040cb882a0bd421340c581ca095a015c0d5005502ce3a893df082102c63e182ec81330fec31782208113291c8134083892e149c2ee407f8cba0daa032c065001901a61f4849280af11cc17480ed0339007600e84c8809301245bf8083175a01fc37a806914e6015c4b6808b00fa022460c87250f1a1c741f580b0811317e432f82e1029e1a9a024c06914e6022c0418bad059a27ec03f805712da012460c85f90fc6302c0898471025a0ff2041c07f00ae25b40e8823b00c602ac041407f93f6022c0448c1701322eb4148805712da))) (q (q (ReplayFast.packedGroup 6 0x100c226831a824f11fc7bd404ba68e079c093804b103a0512093d25700e1032699e8238811b017c0468ed5029a01c402981a306be37fc497898b043e46c47aa81ed02c90236069805f1daa0a54038805303460d7c0068dff01160fa41f78123252203fc093405f82be017c0138359069e067c7ba40898a4602e202fc089011a00fc0648edd0d5e0e041d683a91c163e4c0a5800d0346017c3c0414b8ce2053a064c08d0b7a45341a88381075a0ea40cf839f1c0213b47b9408da34e0232044d1a7011202367cd819f06a23de2044c08d01124d1c8a683c30082469c06482728113453401f8191096a0222046c03f011a409c27b914d0082469c0d58191029a12d426084d105f2052c139825901e502368d38041032a469c04685bd0093034c024419590fa00320afd347033e3ddc9a383511f31010601f80790346475c02093ae829f10d40ef40658dd2196a003c6df0c0e057c003819527961f242dc8b1c80b301640eb806526ad026e2fc86eb0136217c0a7417b82f6496a072c5b701c907ce0259134821f043c76841ef8096125a0f6c04b243d079e025939682070b4408141e389860b0a0d6c2c70359001e36f800683c3012c5ed41df8a3e079c20e90d082a7012c89a852902a506fe16d830f061a137a00bc04b092e16342fa81bf002d07760458a4300fa04620d8c1dd0361070e5b9868282ef012c464417382e6068a097c053034504863c081a2822318a45b488b28107012c04140e781ea3b8a018c6df0061032688180e701ee0eb4863408d9f263e6c0068f8702ee3b7202dc21d1b91011604080cd01920234022805b024202040ef86091036150c31c4045819a02040468121008a0afc08840c988f20322088c2370f121cac08881c308f604ba02dc081057e1e3c02d8045046e03320efc24700d1016e046812101020334172805b02220334398880501910486040828f01990026004833a811f0024090401f803e023a00cc01f0031015e004805680f3002403c41dd80122e3206dc00901b503be00480ee83b7007c0ef41d98012090a04ec0090139075e00487a8839f002419e41cd801213a20b6c00902d9072600485e0838f002418941c18012164a0dfc01f0a0d049600481248377002419441b7803e220a0dac00911ed0136004804c8003007c00041b3803e08320d8c009036d06ae0049282834700248b1419f80121c3a0cec01f10dd065e0048444818f002406341938012240a0c8c0092435063e00f8b82831b00245b3418b80122caa0c4c00907e1061600487b2830700245a0418180120eea0bec01f0f4505ee004926082eb007c0c24097803e025a0b8c01f06c105a600f873682c700249d5415780120ee20aac01f0bd90536004925c829300244b240a7803e029a0a2c0090499050600488e0827b0024473412d8012245202ec00900b9049e004890a8247002446a411f8012244208cc0091275045e004893c8213002449f41058012236207ec009123903c600488ee81d3002448040df8012248a06cc00912cd0356004891881a3002446f40cd801223aa064c00912e10316004896e8177002449c40b98012256a05ac0091241027e00488e281230024474408d801224ca040c009130901de00488fc80eb0024469407380122602034c0091305019e004891e80c3002446d405b801223fa02cc00912810116004894e807300244bd40338012239200fc009003d00c62f4881e805b13ac6d1402ba45215744a5402981d201ea012c04504ed002e8d383c08013002c5a381cf02f21bd4064805b00b208f406880d5004a00a42508299054e2a1466d8b8102020424321802d091a049c27f852f09220d94117866b028a0b7414b82cb03ea048c3a98381005600c42e883550012375478482a91d8900263df84211b7e3aac0048e60806303241aa8e2f1e024a4c7a1402b8492021c045802b00623f3c2de8fcc806303140ec876f0e9a079475e854b1ded00ae7a785bd1ea1009600580d1048a016402d8b47039e00ac8a685db0ace469c130400b804a0924018802900a6352492b834109fa00cc880939712d203541e383c10402130403a91e308a611640058245027900ce018802500521f7c92b8d4900a6073c12491eb0072114c03080cd012200ca030c245007200a41a0824901be01a407e403980520d0412484831ef6124c1f480b8806700ec033403181aa002c012824900b6091411e8031006605ec17d802900a602ec1249101007201840398a6e80c300a402983a30e8a0b2c865811e80732a3c1a38127272e1742019c0310176073c02d80250052014c124850b271a13940c6839d068e07748f585d080630914005802500520924045833507d2142c9c6818d0571002e012824901aa00c404583e90492022c01280d50192091411e800b1dba382c7b5852525260a6c43881271efd00c601c8355125e01cc4c54025848a0354018803f039e00ac02c823d00ee469c9a380d101024e340bd914d00c213041d480330ace44f4012825f0a190186124849302f60cd40e784db275e1b2c09383e302d601843a286c308a60b2a040c47f00ef073c06a802b048a00c401f809f231602d48da86c90d8e04b407a82ed234e01dc068856680ef22fc0b2833512fa23e2023c4b5065500c606a80d10062073c11e803f0492011c040835906a2009c9a388f107f6) (ReplayFast.packedGroup 6 0x1840b9884880c300040254019803206bc0f0405b847600ce00080c3028a00240199161029100ce0a2907100020b940048033000205147bd8083268e030c8c68017a0e205cc00b404d8dca17a44099184806701242d480c4805b3adc02d810e805701ac1f58021809a0004066802d00c2008403d802b006601d409a82931de501360a0804d005600cc1f983f5056a027a026c02d00ca04f40308021005600cc03a804d02064372026c02100ea0184168802b00660244026807b01ad00b6016812280f700ac019802100ea12a4032c001019900b60108075005600cc09e8001001203340ee80910dc20b4c2549165104e20547bd8467028217a42a184d70ea900ae032813d22c200b2010c143000203340158651004100ae00080cd0286019403d807f071600aa03fc001019a050c0ab938d005501ee09e807f01a216740a180610246000406682cf03ba1ba41788da30c4a1e143c3807b0916202404886230eb501fe032814300c2048c00080cd059e051409e916121023d2c83f85b300661b2437a809100fe368c3c38809020e050203fc157261a42645cf4021820a00840a0402b828219b401581dd024500ae04f807b00420414328802b027a1b8404885e90cf6209c40a84f8804304f401084ab094a01ac019813f005b0f8c0684021805a2d1c0158145005a1bd40e5809f004200cc25c90c70a1e02dc2b18f1b046a0aca010c123027a15b41fa802080f715bc032c06500d500b609e81230ada00ac03080910bd200b407d815680cb0fa409e402b80c20b3c0914021827a1b840948060802f12d4004827301ee15d423f86fb000241c416d857500e211440e48191271a2dbc18b817717b900260e88b47231a08ec0048017076a0edc00983a901b6002c0c8814d018e0cbc401840909ee03ca00bd18d0012130425a8b4720e200040df807080134534004401380f24632004cf7b047646345a38085029a12845c08cdb1a9205440544001802644fc0d380010b0a16341d58a0f028a06a40d284bf0226002437790db0042073c00b85b10b660c5200bc3ab028a005c0898015029a056c11c816307ba0f32010c00108ca004e0d880010756051400488a480030004010800900ca004c2fc86a10bce436c67884a320e200ac03f80af00f6387481080a3084901ee04580e500f601ac15c8acd25ae1fdc550407f8bf233c40a28f4b00fe001403d806b00b20b34360808880ff453470e402b8bf233c4015815d1c390196000806518f60b84173806d82c606c2015c07b005601aa032c0210d1e026c32f86cf0002436c67884a300121bbc13b91e323ae12ec70e807b00d641c4015401d866e007429f402b800a03fc02c89d10d82077c05c850100c9008637784db0352069c1fb918d0002002486d8cf1004203848a6810d00d6001403d814501fe00ac2fa85fd001e01c422882c3085e197c05389d1067e068c08a402b80f6453435686a5244e00ac1d88401043205fa015d22707b606c2010c3f708fe17e427840018dde4b5407c84bf040644fc1de83c7035201b400085f908fa49c45da836307b601540a2400181f212fc1de83c704064b5437790db019e063401080010e8601fa010c6ef21320b8401540018012080c07c84bf078e436c067818d077a0084036913f0352069437782bb011e17d42fe800104da4164344809703c601c204bc155248500061338263225200041fc86b2811f4b5407c84bf078e436c067818d0dde01fe93890a90d4a09cc09280c0804303dc1c6827280131bbc86d93e3096e1cb426d81a503520084036809705c242640478cf105920dbc00481da8043008403f872d0dde12dc26d81a506e60f449f1847f0362052c2d9814480ff1bbc25b84db034a0dcc1e885f908fa102c059827280431bbc25b84db034a0dcc0d481a727c61cb4240866d070201fc07c916106de025c1e382e10b1a005c0108a0f033a474c02b8e091c1e37d46ff82450966172c3ec8520804312dc07c83c70dde1cb426d81a5035201fc04b93e305c246c400b858d06de0dcc0d390db037605140048a0f0d321b543db8891004207020ddd161037509167048e0f086237fa04bc65d0d521aac2fa8097002e32242d7833707b5090e42d8a05142105c61de8171078d09060f6807d00e508fe83f925306ea05aa044c08903bd08f68bc81448087014c1af404182da440c1d68043221e010413b402ba2524494015423783d209da0eec0cd0ada04f20d9c2290289008e77883551e05004e25f84b70d0e1a4c2fe85f50026076c19b81b2802722a425f84b70ab631fc0a28013114a0de2009c013004602f2069c0d303b900260698008810b034c04240ef81a603ba0ecc0d303b10276069809c8117034c045422581a608920e7c0d3039d06660698198824b034c09241bb81a606ea0dac0d3036906c606981b0832f034c0cb423181a62b72117c0d30925058e0698162845b034c596414981a605220a2c0d3028904f6069813c8233034c08c422b81a6290a10fc0d31709087606989b6842f034c589407781a601da108c0d3164101ce069807280d3034c034406781a6019a106c0d3160107fe0698a2e83fb034c53641fb81a628da0fbc0d3184d07d60698a8883db034c54341df81a62f920ebc0d31715067e0698b22832b034c616403981a600e20afc0d31501053e0698b1e8297)) (q (ReplayFast.packedGroup 6 0x1c0048001164a037c0cf80250da62bf2012c00900474e3409340078046001c00482110ee219440a181ff00c604cc01840078012001c0088a9a800f00942b5856d1522001c07486d3271a2a32003c06308f22a540038741152d009603186e1004609fc0a183ef01e1008e10683ef0259007e0e584e302f1000e0018144802f09dc9cc826c800f17a40034015a5e604aa001c015000608a400b801f0022003c49580270c5600e4133803304d614ac01a80dd00463c144218f1e8047003c2958035002224ac013862b007200948d38022804b088c0124039801e05640498223022100ce01c8ecc803f005c007801f011a0d5c570401f802e00cc008862f0c5a469c01e401782da00560018011002e00ec00a805d273e061200bc00f013218ca001c00302da005c00f403d801e2aec785401f8022003c00e88f911e2469c09b401d801e1742001c017003a000c00783550435000e00b8975002e000c0078f4704263c2200ec017001e01040b54017802e007400f81cd047600f200fc01d0322005c13682b1047600f401d82d9003e05ea01ec0110c42003c1fd82210a8611a4117401f8466007400b826d055e09dc2ec8191029a08d400f803d22f2415c24c841f09a60a3201ed17906f5007e8d3814d001e061c00f84cf047d007e00783bc803b005c0a680110c42426410784f50a0a0074136819112ae098a00ec00f039a19d40978079078a272c0d84017802e0b7c00b823b032205b40e5814d213200740ba84c100d900760b6800f02de058c1e181b0802f08ec0a68233002e1b2400e82ab041e0a940c8828509a6102417c81b90356114c03840178476005c00ec20700020bb200bc23b029a083c17082ad046a02fc0b9806f234e01c2008c011003a007c0a280010dea005c1768043007a081c15284f302e606da021c01f028a004400e8b4700aa003c0b6819111f204c43d28751069a02f401f8086802f007c0a28011002e0e3c23e80550ade45340384017839600449c881cb003e0514119801d008613d415581b90022005c0c882f90c262202021c011003a005c19784a100e100f6076820702d100e60078f53044637e2019c00f148100966fc88451bc1007e0048010803b0074020804300e10076007801d0c660d64110401d801e05ac008814d15de00640978071234e45342b78024803309b413b81670659004600c801d002205b400f814900020bb4152823d09ca003c0e7810b0119007e00c803d0289004600e80190066004401f82df02da05340c8800f00e2007c478820f09fa058c1a2401f828a436c01c881d041e13f427a850519b64e3413185ff003d00e61a080568067017400e82df00a600640cb8148803b00640a2801d06be014c8bc8148803b0064007822100660004203835501ea0072019c019001e00cc319800f07f611fc9c681ce8067006400783fb21b611bc8a2938d0b3608bc121815708ee15b44ec8a0b059e071408d401d801e039c70882231f49006611d9071057e050c00c8073042209040f680ab037a0fac0a4918d03be458425181f7026a058439c8599101d006600c856d0dc20fbc8c680b50946167c0d085c7022d0066000819507de020200bc6f5029a1522007c0170066207400e8001268e079c00c862102ee01c418a80c9068a0d04365800f0022073c9e1852705b644f2019c01d00024d1c00b81f3040a149c038812f0799007600b823b0002012c2ac814d041d005e000801901860e040a286fb1ef64f0c019801d268e020c8c681810a86388c00b87bf1ba9007600c80330dca0514838800105b6159401c807d0092167c00e85430b7e1fe439a804502124dcc06c4045803200cc37280490b3e15940a280390a8616fc3fd88090ff21de403e9071057e0b6c88b882d017500760a28001018646349a386fb278600e403e916103123dec041817720e20b6c46680330092167c00c86e522220afc0e886210aca150c03885bf003a1fec9c68809008a008400b833322ca2312024c03900fa00cc0a28f7b08ce41c415f80010df64f0c00c80c30aca037c2a1804901aa458407e80630312013435f875480930f8c0194039828a000437d93c31ef6030c0419347231a005c0da4033828a41c400082db057e1bec9e180190186159401980d3007207fc0fa807703f21b7c02483e503f901260fa916102be08c44434039828a000437d93c320e20b6c01980d30032030c2b2807d01de019c034916103f21b7c0c485328067051483882bf00021bec9e182db01861594024803301de019c08c916103f2195c01c4049828a41c415f80010df64f0c16d80c30aca07fc11581f908c2195c0fe916102bd00ce00c80010186159401980ab015a067c10b86df0ae645840a74033828a41c400082db03a21bec00c80c30aca00cc0eb86df0ae6087c25a84da806706f40a29071057e000400c85650066067c36f90ed095e0122019c1f9044e06b43ae40198002079c0bb8033003204ac02d81ef0a4e05f419681f30385016e02d800100122d1c030812100dd01869a3805500e1016e000856f0185006601980190286000406184c100b60b7c0a9803c80b7000406184c1039604e49dd805b09ea149c13b81cd0276018202dc00103e607aa00cc0330002016c0f48019007b20740a440198002006411a806f04de00f409780eb031e052200cc0010032) (ReplayFast.packedGroup 5 0x31ef6000c000800b000a009c83882e50b8e001c03481d703ea02ac010880e800f00442a1800f02da053405888f8800b000c009800b0022003c013907105ca171c0048001001a179c133814d02da02c40038005019623e413d847f271a08b40fc8095044a28f2009c00300160044007802720e20b942e38009000211fc9c6800d04d6099c405814d003605b48d38007000a032c0438017042a23e41b2827b006e08b41a981fa801b000c005800f004e41c417285c7000205b40a680b1004a001a005c00320e20b9400180090002002c9c680348017000c004847e800f000c1fd88f105b6007a001c0030116005400c801d002606cc003801500320534006800a802b0054001808b0a860fbc08f4015802606cc003814d001a0054005c003001500561aa808c800f00540034005800a00b200fc2290411006e114820a8033001476e4017800a498a005c08b07de060a002c00b000a475c00281a300a601c2009c1a3009e071c00f81208017001400980050346014c0e3800b011a000400b81cf00e20474928827504ca1b2407a907f04a5005e2b7812080170c8c0384005800a4534002800b0356013c0a6819100be00fc00b81cf03a241c48c6804705f1005e00080090ade443c0a2875100de08e2005c1ab00a2053401f938d03a6494413a86c9000241fc093825305da03d2002c00b029a1e7400280170b8e08ec104801920e20b9400080c30036174404583ed0325006e0ec80290429006600b800b000a008a00bc00b000a000406183650f3a00bc0f287470eda000c0ec8017066a4df200bc1450452000c0ec879d0002030c13c82d703e20a72002c14d03221e7400486f5168e051400a800d000a072c3e38019002d00160048621168e1bd43ce8001002205340618019000a4df41f58182803300c400d400d8dea002430980190a920492002c059000a00a4006811505a22d32005c00b20e20514001826d04ee00cc0c88381000201c44b4823700a60d1c92b81711e960754015401d87de062a005c16d00660534000800b0b8e3dec172823b041211fc9c6801d006b064c1f7808a801705b4019814d03220e040008003028a00d44b4880b014a002c1e3820101c645e4029802b068d00d60a28003013a058c0b2881c803300241c9861300320492019c62100222d1c37a8009029a051400a809d02c6066440e803108d212840cd826c806305140cc881d055a0402015d38d039e00ac04683550a5900ae38481470119009e11d8006804306b438b4007828a171c003899900020082012c0a111f218ac00840218286001c4dc8021043a00ac4c48af7136a0f9c8b089b0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28168 : (runProg 6 (evenMask 217) (s28168,get4 s28168 0) p28168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R Z7846 u116 116),(R u1 Z3 1)⟩,⟨Z1046,(R Z5042 u76 76),Z1046,Z1046⟩,⟨Z2121,Z5831,Z2121,Z2121⟩,⟨Z3018,(R Z6973 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z263,Z4334,Z263,Z263⟩,⟨Z1364,Z5184,Z1364,Z1364⟩,⟨Z2295,(R Z6122 u92 92),Z2295,Z2295⟩,⟨Z3202,Z7126,Z3202,Z3202⟩⟩,⟨⟨(R Z480 u26 26),(R Z4784 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z6346,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7280 u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z717,Z4901,Z717,Z717⟩,⟨Z1924,(R Z5692 u106 106),Z1924,Z1924⟩,⟨Z2781,Z6659,Z2781,Z2781⟩,⟨Z3602,(R Z7665 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1094,(R Z5082 u86 86),Z1094,Z1094⟩,⟨Z2145,Z5856,Z2145,Z2145⟩,⟨Z3071,Z6997,Z3071,Z3071⟩⟩,⟨⟨(R Z296 u86 86),Z4494,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1470,(R Z5343 u86 86),Z1470,Z1470⟩,⟨(R Z2347 u111 111),Z6163,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3222,Z7163,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z557 79),Z4811,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5506,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6478 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z7412,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4943 u76 76) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1940 40),Z5727,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2826 63),Z6695,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7692,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1216 88),(R Z5131 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2189,Z5947,Z2189,Z2189⟩,⟨(R Z3118 u116 116),Z7036,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4661 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1502,(R Z5371 u86 86),Z1502,Z1502⟩,⟨(R u112 Z2389 112),(R Z6211 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u63 Z3242 63),(R Z7196 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4850,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),Z5623,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2661 36),Z6546,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3462,Z7459,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4984 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1973 u104 104),Z5750,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2889 88),Z6899,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3707,Z7736,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4154,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1268 90),Z5162,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2238 u111 111),Z6079,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3162 127),(R Z7079 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4744 u76 76) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1533 90),(R (R Z5401 u86 86) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2510 49),(R Z6258 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R (R Z7237 u82 82) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,Z4877,Z695,Z695⟩,⟨Z1893,Z5654,Z1893,Z1893⟩,⟨(R u113 Z2744 113),(R Z6590 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3531,(R Z7643 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5023 u76 76),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z2033 40),Z5808,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2956 113),(R Z6927 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,(R Z7766 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R Z5048 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2131 u106 106),(R Z5838 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6978 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z270,Z4346,Z270,Z270⟩,⟨(R (R Z1392 u83 83) u92 92),Z5191,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2319,Z6134,Z2319,Z2319⟩,⟨Z3210,Z7133,Z3210,Z3210⟩⟩,⟨⟨(R u90 Z502 90),(R Z4791 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1630 u24 24),(R Z5474 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),Z6418,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R (R Z7290 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z721,(R Z4906 u76 76),Z721,Z721⟩,⟨(R u40 Z1928 40),Z5705,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2791,Z6670,Z2791,Z2791⟩,⟨Z3616,(R Z7677 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5087 u86 86),Z1129,Z1129⟩,⟨Z2149,Z5867,Z2149,Z2149⟩,⟨Z3085,(R Z7006 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z300,Z4530,Z300,Z300⟩,⟨Z1480,(R Z5350 u86 86),Z1480,Z1480⟩,⟨Z2358,(R Z6174 u82 82),Z2358,Z2358⟩,⟨Z3226,Z7169,Z3226,Z3226⟩⟩,⟨⟨(R Z586 u4 4),Z4830,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1757,(R Z5591 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2573 113),(R Z6487 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,(R (R Z7431 u92 92) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4950 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1955,(R Z5732 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2841 127),(R Z6703 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,Z7703,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4062 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5139,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2214,(R Z6038 u83 83),Z2214,Z2214⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7043 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z353,Z4699,Z353,Z353⟩,⟨Z1509,(R Z5384 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7201 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4854,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z5631,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6554,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,Z7488,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z787 79),(R Z4993 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5793,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6904 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,Z7754,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4186,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),Z5166,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u36 Z2244 36),Z6087,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3166 127),(R Z7108 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4749 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1542,(R Z5406 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2518 49),(R Z6278 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,(R Z4883 u106 106),Z703,Z703⟩,⟨Z1899,Z5660,Z1899,Z1899⟩,⟨Z2764,Z6607,Z2764,Z2764⟩,⟨Z3553,(R Z7648 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z934,(R Z5028 u76 76),Z934,Z934⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5816,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2977,Z6936,Z2977,Z2977⟩,⟨Z3773,(R Z7788 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R Z5056 u76 76),Z1075,Z1075⟩,⟨Z2137,(R Z5844 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3050 127),Z6982,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z275,Z4366,Z275,Z275⟩,⟨Z1413,(R Z5318 u86 86),Z1413,Z1413⟩,⟨Z2329,Z6147,Z2329,Z2329⟩,⟨Z3214,(R Z7142 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),(R Z4797 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1655 u92 92),(R Z5481 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2541,(R Z6438 u116 116),Z2541,Z2541⟩,⟨Z3376,(R Z7305 u83 83),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z728 15),(R Z4913 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,(R Z5718 u106 106),Z1932,Z1932⟩,⟨(R Z2801 u86 86),(R Z6679 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,(R Z7681 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),Z5116,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,Z5883,Z2153,Z2153⟩,⟨Z3092,Z7027,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z317 15),Z4546,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1491,(R Z5360 u86 86),Z1491,Z1491⟩,⟨Z2368,(R Z6191 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3232 63),(R (R Z7173 u82 82) u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4836,Z618,Z618⟩,⟨(R Z1763 u106 106),Z5600,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2598 49),Z6519,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,Z7439,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z749 79),(R Z4958 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1959,(R Z5737 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2850 127),Z6711,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3692,(R Z7724 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4114 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1256 u26 26),Z5143,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2223,Z6058,Z2223,Z2223⟩,⟨(R u63 Z3128 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4730,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1516,(R (R Z5390 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u112 Z2493 112),(R Z6227 u82 82),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3254 127),(R Z7225 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z685,Z4868,Z685,Z685⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5636 u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u49 Z2719 49),Z6562,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,Z7595,Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5005 u76 76) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2019,(R Z5797 u106 106),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R Z6908 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4266 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5173 u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u36 Z2251 36),Z6095,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3194,(R Z7113 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),Z4757,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5411 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6306,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R Z7252 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,(R Z4888 u106 106),Z708,Z708⟩,⟨Z1906,(R Z5673 u106 106),Z1906,Z1906⟩,⟨Z2771,(R Z6618 u116 116),Z2771,Z2771⟩,⟨Z3561,(R Z7655 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R Z939 u20 20),(R Z5033 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5821 u106 106),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z2992,Z6944,Z2992,Z2992⟩,⟨Z3813,Z7833,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R Z5077 u86 86),Z1084,Z1084⟩,⟨Z2141,(R Z5851 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z6990,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z288,Z4470,Z288,Z288⟩,⟨Z1452,(R Z5324 u86 86),Z1452,Z1452⟩,⟨(R Z2342 u111 111),Z6155,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3218,Z7159,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z550 79),Z4805,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6454 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,(R Z7353 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4937 u76 76) u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u40 Z1936 40),Z5723,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2805 u86 86),Z6687,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3639,(R (R Z7685 u92 92) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1181 u83 83),Z5125,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2157,Z5915,Z2157,Z2157⟩,⟨Z3096,(R Z7031 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z334 79),Z4610,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1496,(R (R Z5366 u86 86) u106 106),Z1496,Z1496⟩,⟨(R u112 Z2378 112),(R Z6199 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3237 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4842 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5607,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6534,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7444,Z3455,Z3455⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4965 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1969,Z5742,Z1969,Z1969⟩,⟨Z2860,Z6890,Z2860,Z2860⟩,⟨Z3701,Z7728,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z4127 u86 86),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u90 Z1262 90),Z5157,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z6067,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z7058 u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4739 u76 76),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨(R Z1525 u26 26),(R Z5395 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6242 u83 83),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3261 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,Z4873,Z691,Z691⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5645,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,(R Z7639 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5802,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2947 113),(R Z6916 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3745,Z7762,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z244,(R Z4310 u86 86),Z244,Z244⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨Z2258,(R Z6103 u82 82),Z2258,Z2258⟩,⟨Z3198,(R Z7117 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z455,Z4762,Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5434,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z6334,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7256 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z712,Z4893,Z712,Z712⟩,⟨Z1919,Z5679,Z1919,Z1919⟩,⟨Z2776,Z6627,Z2776,Z2776⟩,⟨Z3589,(R Z7659 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z1025,(R (R Z5037 u76 76) u106 106),Z1025,Z1025⟩,⟨Z2105,Z5826,Z2105,Z2105⟩,⟨(R u90 Z3004 90),Z6966,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3826,Z7839,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7848,(R u1 Z4 1)⟩,⟨Z1048,(R Z5044 u76 76),Z1048,Z1048⟩,⟨Z2122,Z5835,Z2122,Z2122⟩,⟨(R u63 Z3019 63),(R Z6974 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z264,Z4338,Z264,Z264⟩,⟨(R (R Z1388 u83 83) u92 92),Z5185,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2300,Z6127,Z2300,Z2300⟩,⟨Z3203,Z7128,Z3203,Z3203⟩⟩,⟨⟨(R Z483 u26 26),(R Z4786 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1627 u24 24),Z5455,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),Z6347,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R (R Z7284 u82 82) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z718,Z4902,Z718,Z718⟩,⟨(R u40 Z1925 40),Z5693,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2782,(R Z6662 u116 116),Z2782,Z2782⟩,⟨Z3613,(R Z7673 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5083 u86 86),Z1095,Z1095⟩,⟨Z2146,Z5861,Z2146,Z2146⟩,⟨Z3073,(R Z6998 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R Z297 u86 86),Z4502,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1471,(R Z5344 u86 86),Z1471,Z1471⟩,⟨Z2348,Z6166,Z2348,Z2348⟩,⟨Z3223,Z7165,Z3223,Z3223⟩⟩,⟨⟨(R Z562 u76 76),Z4812,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,Z5507,Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z6479 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z7423 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4944 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1942,Z5729,Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z6698,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,(R Z7694 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1217 88),Z5135,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2205,Z5951,Z2205,Z2205⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7038 u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4662 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1503,(R Z5372 u86 86),Z1503,Z1503⟩,⟨(R u112 Z2390 112),(R Z6214 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3244 63),(R Z7197 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4851,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),Z5624,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),Z6547,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3465,(R Z7476 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R Z4986 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1974 u104 104),Z5752,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2900 88),Z6900,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3708,(R Z7738 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4158,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5163,Z1287,Z1287⟩,⟨(R Z2240 u111 111),Z6082,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3163 127),Z7080,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4745 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1536,(R (R Z5402 u86 86) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2511 49),(R Z6262 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z7238 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z696,Z4880,Z696,Z696⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨(R u113 Z2745 113),(R Z6591 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R Z7644 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z887 u20 20),(R Z5024 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5809,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2958 113),(R Z6930 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,(R Z7767 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3848,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1071 u86 86),(R Z5049 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2133 u106 106),(R Z5840 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z271,Z4350,Z271,Z271⟩,⟨Z1400,Z5192,Z1400,Z1400⟩,⟨Z2326,Z6138,Z2326,Z2326⟩,⟨Z3211,(R Z7134 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4792 u86 86) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1631 u24 24),Z5478,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),Z6430,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R (R Z7291 u82 82) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z722,(R Z4908 u76 76),Z722,Z722⟩,⟨Z1929,Z5706,Z1929,Z1929⟩,⟨Z2793,Z6671,Z2793,Z2793⟩,⟨Z3617,(R Z7678 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z5093,Z1141,Z1141⟩,⟨Z2150,Z5868,Z2150,Z2150⟩,⟨Z3086,Z7007,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4532,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1481,(R Z5351 u86 86),Z1481,Z1481⟩,⟨Z2365,(R Z6182 u82 82),Z2365,Z2365⟩,⟨Z3227,(R Z7170 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R Z587 u4 4),(R Z4831 u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5593,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),Z6494,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7432 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4951 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1956,(R Z5733 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2846 127),(R Z6706 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z7709 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4070 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1228 88),Z5140,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2217,Z6042,Z2217,Z2217⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7047 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4702,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1510,(R Z5387 u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6222 u82 82) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7217 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4856,Z669,Z669⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5632 u106 106),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2707 49),Z6555,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7573 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4997 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u40 Z1978 40),Z5794,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2921 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,Z7755,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4254 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1333 90),Z5167,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2245,(R Z6090 u116 116),Z2245,Z2245⟩,⟨Z3175,(R Z7109 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4750 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1545 90),(R Z5407 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2519 49),(R (R Z6282 u83 83) u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3291 127),(R Z7246 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,(R Z4884 u106 106),Z704,Z704⟩,⟨Z1900,Z5661,Z1900,Z1900⟩,⟨Z2767,Z6610,Z2767,Z2767⟩,⟨Z3555,(R (R Z7649 u92 92) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z935,(R (R Z5029 u76 76) u106 106),Z935,Z935⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5817 u106 106),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R Z2987 u26 26),Z6937,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3774,(R Z7795 u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R Z5073 u86 86),Z1081,Z1081⟩,⟨Z2138,(R Z5845 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3051 127),Z6984,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z282,Z4426,Z282,Z282⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5320 u86 86) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2330,Z6150,Z2330,Z2330⟩,⟨Z3215,Z7144,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z519 15),(R Z4798 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5485,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6439 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R (R Z7338 u83 83) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),(R Z4915 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1933,Z5719,Z1933,Z1933⟩,⟨(R Z2802 u86 86),Z6682,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3632,(R (R Z7682 u92 92) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),Z5118,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,Z5903,Z2154,Z2154⟩,⟨Z3093,(R Z7028 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),Z4550,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1492,(R Z5362 u86 86),Z1492,Z1492⟩,⟨(R Z2369 u48 48),(R Z6194 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3233 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4837,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2607 49),(R Z6522 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3451,Z7440,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4959 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1960,Z5738,Z1960,Z1960⟩,⟨(R u127 Z2852 127),(R Z6884 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3694,Z7725,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4118 u76 76),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1257 u26 26),Z5145,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨(R u63 Z3136 63),(R Z7051 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4733 u76 76),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1520,(R Z5391 u86 86),Z1520,Z1520⟩,⟨(R u112 Z2499 112),(R Z6230 u82 82),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3256 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,(R Z4869 u106 106),Z688,Z688⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5637 u106 106),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2727 113),Z6563,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5006 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,(R Z5799 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2940 113),(R Z6912 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,Z7759,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4270 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5175 u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2252,Z6098,Z2252,Z2252⟩,⟨Z3195,(R Z7114 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),Z4759,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z7253 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z709,Z4889,Z709,Z709⟩,⟨Z1911,Z5674,Z1911,Z1911⟩,⟨Z2773,(R Z6619 u116 116),Z2773,Z2773⟩,⟨Z3575,(R Z7656 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R Z940 u20 20),(R Z5034 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z5822 u106 106),Z2083,Z2083⟩,⟨(R u90 Z2995 90),Z6945,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3816,Z7835,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,(R Z5079 u86 86),Z1085,Z1085⟩,⟨Z2142,(R Z5852 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z6992,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z291,Z4478,Z291,Z291⟩,⟨Z1464,(R Z5325 u86 86),Z1464,Z1464⟩,⟨(R Z2343 u111 111),(R Z6158 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3219,(R Z7160 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z551 79),(R Z4806 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6455 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7356 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4939 u76 76) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1937 40),Z5724,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2806,(R Z6690 u116 116),Z2806,Z2806⟩,⟨Z3641,(R (R Z7686 u92 92) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4002,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5126,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2158,Z5931,Z2158,Z2158⟩,⟨Z3097,Z7032,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),Z4612,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1497,(R Z5367 u86 86),Z1497,Z1497⟩,⟨Z2382,(R Z6202 u82 82),Z2382,Z2382⟩,⟨(R u63 Z3238 63),(R Z7191 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4846,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R Z5618 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7450 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4980 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1970,Z5744,Z1970,Z1970⟩,⟨Z2870,Z6891,Z2870,Z2870⟩,⟨Z3703,(R Z7730 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4130,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u90 Z1264 90),(R Z5158 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2235,Z6070,Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z7062 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4740 u76 76),Z406,Z406⟩,⟨(R u90 Z1527 90),(R Z5396 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z6246 u83 83) u92 92),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7234 u82 82) u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z692,Z4874,Z692,Z692⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5646,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u113 Z2738 113),Z6579,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R (R Z7640 u92 92) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5804,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2952 113),(R Z6917 u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3746,(R Z7763 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z247,Z4318,Z247,Z247⟩,⟨Z1343,Z5180,Z1343,Z1343⟩,⟨(R u36 Z2262 36),(R Z6106 u83 83),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3199,Z7118,Z3199,Z3199⟩⟩,⟨⟨Z459,Z4763,Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z6335,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7262 u82 82) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z714,Z4895,Z714,Z714⟩,⟨Z1920,Z5684,Z1920,Z1920⟩,⟨Z2777,Z6654,Z2777,Z2777⟩,⟨Z3591,(R Z7662 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z1037,(R (R Z5039 u76 76) u106 106),Z1037,Z1037⟩,⟨Z2107,Z5827,Z2107,Z2107⟩,⟨(R u90 Z3006 90),Z6969,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3827,(R Z7841 u116 116),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,Z7851,(R u1 Z5 1)⟩,⟨Z1063,(R Z5045 u76 76),Z1063,Z1063⟩,⟨Z2125,Z5836,Z2125,Z2125⟩,⟨(R u63 Z3023 63),(R Z6976 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z267,(R Z4341 u106 106),Z267,Z267⟩,⟨(R (R Z1389 u83 83) u92 92),Z5186,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2316,Z6130,Z2316,Z2316⟩,⟨Z3208,Z7131,Z3208,Z3208⟩⟩,⟨⟨(R Z484 u26 26),(R Z4788 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1628 u24 24),(R Z5457 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z7285 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z719,Z4903,Z719,Z719⟩,⟨(R u40 Z1926 40),Z5699,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2787,(R Z6663 u116 116),Z2787,Z2787⟩,⟨Z3614,(R Z7674 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,(R Z5085 u86 86),Z1096,Z1096⟩,⟨Z2147,Z5862,Z2147,Z2147⟩,⟨Z3075,Z6999,Z3075,Z3075⟩⟩,⟨⟨(R Z298 u86 86),Z4510,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1478,(R (R Z5345 u86 86) u106 106),Z1478,Z1478⟩,⟨Z2354,Z6167,Z2354,Z2354⟩,⟨Z3224,Z7166,Z3224,Z3224⟩⟩,⟨⟨Z577,Z4827,Z577,Z577⟩,⟨(R u36 Z1723 36),Z5508,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2551 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z7424 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,Z5730,Z1943,Z1943⟩,⟨(R u127 Z2837 127),Z6699,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,Z7695,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5136,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2211,Z6030,Z2211,Z2211⟩,⟨(R Z3120 u92 92),(R (R Z7041 u82 82) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z346 79),Z4697,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1504,(R Z5382 u86 86),Z1504,Z1504⟩,⟨Z2394,(R Z6215 u82 82),Z2394,Z2394⟩,⟨(R u63 Z3247 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4852 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),Z5629,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2669 u20 20),Z6550,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3467,Z7481,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z766 15),(R Z4988 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1975,(R Z5789 u106 106),Z1975,Z1975⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6901 u82 82) u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3710,Z7740,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4170,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1320 90),Z5164,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2241 u111 111),Z6083,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3164 127),Z7081,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4746 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1538 90),(R Z5403 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2514 49),(R Z6270 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7243 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z697,Z4881,Z697,Z697⟩,⟨Z1896,(R Z5656 u106 106),Z1896,Z1896⟩,⟨Z2753,Z6595,Z2753,Z2753⟩,⟨Z3538,(R Z7646 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5026 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5814,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2961,(R Z6934 u92 92),Z2961,Z2961⟩,⟨Z3769,Z7768,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u86 86),(R Z5050 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2134 u106 106),(R Z5841 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6980 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z272,Z4358,Z272,Z272⟩,⟨Z1401,(R Z5314 u86 86),Z1401,Z1401⟩,⟨Z2327,Z6139,Z2327,Z2327⟩,⟨Z3212,Z7135,Z3212,Z3212⟩⟩,⟨⟨Z512,(R Z4794 u86 86),Z512,Z512⟩,⟨(R u88 Z1646 88),Z5479,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2538 113),Z6431,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z7292 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z723,(R Z4910 u76 76),Z723,Z723⟩,⟨Z1930,Z5707,Z1930,Z1930⟩,⟨Z2796,Z6674,Z2796,Z2796⟩,⟨Z3618,(R (R Z7679 u92 92) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1142,(R Z5095 u106 106),Z1142,Z1142⟩,⟨Z2151,Z5872,Z2151,Z2151⟩,⟨Z3087,Z7014,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),Z4534,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1482,(R Z5352 u86 86),Z1482,Z1482⟩,⟨Z2366,(R (R Z6186 u82 82) u92 92),Z2366,Z2366⟩,⟨Z3228,(R Z7171 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z588,Z4833,Z588,Z588⟩,⟨(R (R Z1760 u100 100) u106 106),Z5595,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6495,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3436,Z7434,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z747 79),(R Z4955 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,(R Z5735 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z6707 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3689,Z7718,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5141 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2218,Z6050,Z2218,Z2218⟩,⟨Z3124,(R Z7048 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u68 Z380 68),Z4706,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1514,(R Z5388 u86 86),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6223 u82 82) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7222 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4857,Z671,Z671⟩,⟨(R u36 Z1821 36),(R Z5633 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2713 49),(R Z6558 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3493,Z7586,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z792 79),(R Z5003 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,Z5795,Z2015,Z2015⟩,⟨(R u49 Z2927 49),(R Z6906 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3719,(R Z7756 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4262 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5169,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2246,(R Z6091 u116 116),Z2246,Z2246⟩,⟨Z3177,(R Z7110 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4752 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1550 u86 86),(R Z5409 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2521 49),(R Z6286 u83 83),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3292 127),(R Z7248 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z705,(R Z4886 u106 106),Z705,Z705⟩,⟨Z1901,Z5662,Z1901,Z1901⟩,⟨Z2768,Z6611,Z2768,Z2768⟩,⟨Z3557,(R Z7650 u92 92),Z3557,Z3557⟩⟩,⟨⟨Z936,(R Z5030 u76 76),Z936,Z936⟩,⟨(R u40 Z2046 40),(R Z5818 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2989 u26 26),Z6941,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3794,Z7796,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z5075 u86 86),Z1082,Z1082⟩,⟨Z2139,(R Z5846 u106 106),Z2139,Z2139⟩,⟨(R u127 Z3056 127),Z6987,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,Z4462,Z284,Z284⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5321 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2331,Z6151,Z2331,Z2331⟩,⟨Z3216,Z7151,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z530 15),Z4801,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6442,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R Z7350 u83 83) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),(R Z4919 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,Z5720,Z1934,Z1934⟩,⟨(R Z2803 u86 86),Z6683,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3635,(R Z7683 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1159 88),Z5122,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,(R Z5907 u92 92),Z2155,Z2155⟩,⟨Z3094,Z7029,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),Z4592,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1494,(R Z5364 u86 86),Z1494,Z1494⟩,⟨(R u112 Z2376 112),(R Z6195 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3234 63),(R (R Z7186 u82 82) u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4840,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1770 36),Z5603,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2609 49),(R Z6523 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,(R Z7441 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),(R Z4961 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1967,Z5740,Z1967,Z1967⟩,⟨Z2855,Z6886,Z2855,Z2855⟩,⟨Z3697,Z7726,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4125 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1259 u26 26),Z5146,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2225,Z6063,Z2225,Z2225⟩,⟨(R u63 Z3137 63),(R Z7052 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R (R Z4735 u76 76) u86 86),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R Z1521 u26 26),(R Z5392 u86 86),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6231 u82 82),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3257 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,Z4870,Z689,Z689⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5642,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2731 113),Z6566,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z7633 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5800 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2943 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R Z7760 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4294 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5176 u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u36 Z2256 36),Z6099,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3196,(R (R Z7115 u92 92) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),Z4760,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6311,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7254 u82 82) u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z710,Z4891,Z710,Z710⟩,⟨Z1912,Z5677,Z1912,Z1912⟩,⟨Z2774,Z6622,Z2774,Z2774⟩,⟨Z3578,(R (R Z7657 u92 92) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R Z941 u20 20),(R Z5035 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2084,Z5823,Z2084,Z2084⟩,⟨(R u90 Z2998 90),(R Z6959 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3817,Z7836,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,(R Z5080 u86 86),Z1086,Z1086⟩,⟨Z2143,Z5854,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z6993,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4482,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1465,(R Z5340 u86 86),Z1465,Z1465⟩,⟨(R Z2344 u111 111),(R Z6159 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3220,Z7161,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),Z4808,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6471 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z7360 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4940 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1938 40),(R Z5725 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2814 63),(R Z6691 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R Z7687 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4006,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5127,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2159,Z5935,Z2159,Z2159⟩,⟨Z3100,(R Z7034 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z340 79),Z4626,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1499,(R Z5368 u86 86),Z1499,Z1499⟩,⟨Z2383,(R Z6203 u82 82),Z2383,Z2383⟩,⟨(R u63 Z3239 63),(R Z7192 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4847,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,Z5619,Z1810,Z1810⟩,⟨(R (R Z2645 u83 83) u116 116),Z6538,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3458,Z7451,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4982 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1971 u104 104),Z5745,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2871 40),Z6896,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3704,(R Z7731 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z4142,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u90 Z1265 90),Z5159,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2236 u111 111),Z6071,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3153 127),(R Z7070 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4742 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1530,(R (R Z5398 u86 86) u106 106),Z1530,Z1530⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6250 u83 83),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3264,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z693,Z4875,Z693,Z693⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6582,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3527,(R Z7641 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5021 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2029 u111 111),Z5805,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2953 113),(R Z6921 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3747,Z7764,Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z261,Z4322,Z261,Z261⟩,⟨Z1355,Z5181,Z1355,Z1355⟩,⟨(R u112 Z2274 112),Z6110,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3200,Z7119,Z3200,Z3200⟩⟩,⟨⟨Z460,Z4765,Z460,Z460⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5442,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6338 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7263 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z715,Z4896,Z715,Z715⟩,⟨Z1922,(R Z5688 u106 106),Z1922,Z1922⟩,⟨Z2778,Z6655,Z2778,Z2778⟩,⟨Z3594,(R Z7663 u92 92),Z3594,Z3594⟩⟩,⟨⟨Z1038,(R (R Z5040 u76 76) u106 106),Z1038,Z1038⟩,⟨Z2108,Z5829,Z2108,Z2108⟩,⟨(R u90 Z3009 90),(R Z6971 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3828,Z7842,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3845,(R Z7852 u116 116),(R u1 Z8 1)⟩,⟨Z1064,(R Z5046 u76 76),Z1064,Z1064⟩,⟨(R Z2130 u106 106),Z5837,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6977 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z268,(R Z4342 u106 106),Z268,Z268⟩,⟨(R Z1390 u92 92),Z5190,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,Z6131,Z2318,Z2318⟩,⟨Z3209,Z7132,Z3209,Z3209⟩⟩,⟨⟨(R u90 Z491 90),(R Z4790 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1629,Z5462,Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z6411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7286 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z720,(R (R Z4905 u76 76) u86 86),Z720,Z720⟩,⟨(R u40 Z1927 40),Z5700,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2790,Z6667,Z2790,Z2790⟩,⟨Z3615,(R (R Z7675 u92 92) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u24 24),(R Z5086 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2148,Z5866,Z2148,Z2148⟩,⟨Z3080,Z7000,Z3080,Z3080⟩⟩,⟨⟨(R Z299 u86 86),Z4522,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1479,(R Z5349 u86 86),Z1479,Z1479⟩,⟨Z2355,(R (R Z6170 u82 82) u83 83),Z2355,Z2355⟩,⟨Z3225,(R Z7167 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z581,Z4829,Z581,Z581⟩,⟨Z1737,Z5589,Z1737,Z1737⟩,⟨(R u113 Z2572 113),(R Z6486 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R Z7429 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4949 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1944,Z5731,Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R Z6702 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3666,(R Z7702 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4058 u76 76) u86 86),Z88,Z88⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5137,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2212,(R Z6034 u82 82),Z2212,Z2212⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7042 u82 82),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z349,Z4698,Z349,Z349⟩,⟨Z1508,(R (R Z5383 u86 86) u106 106),Z1508,Z1508⟩,⟨(R Z2399 u106 106),(R Z6218 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7200 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4853,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),Z5630,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z6551,Z2700,Z2700⟩,⟨Z3488,(R Z7486 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z786 79),(R Z4990 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1976 u104 104),Z5790,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2912,(R Z6902 u82 82),Z2912,Z2912⟩,⟨Z3715,Z7746,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4178,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1321 90),(R Z5165 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨(R u127 Z3165 127),(R Z7107 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4748 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1539 90),(R Z5405 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2515 49),(R Z6274 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7244 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,Z4882,Z702,Z702⟩,⟨Z1897,Z5657,Z1897,Z1897⟩,⟨Z2755,Z6599,Z2755,Z2755⟩,⟨Z3540,(R Z7647 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R Z889 u26 26),(R Z5027 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 Z2040 40),Z5815,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2965,Z6935,Z2965,Z2965⟩,⟨Z3771,Z7782,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R Z5054 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,(R Z5842 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z6981 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z273,Z4362,Z273,Z273⟩,⟨Z1404,(R Z5316 u86 86),Z1404,Z1404⟩,⟨Z2328,Z6146,Z2328,Z2328⟩,⟨Z3213,Z7136,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z517 15),(R Z4796 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u88 Z1647 88),Z5480,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2540 113),Z6434,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R Z7296 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),(R Z4912 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,Z5717,Z1931,Z1931⟩,⟨Z2800,Z6675,Z2800,Z2800⟩,⟨Z3619,(R Z7680 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),Z5099,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2152,Z5879,Z2152,Z2152⟩,⟨Z3091,(R Z7024 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z314 15),Z4542,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1490,(R Z5354 u86 86),Z1490,Z1490⟩,⟨Z2367,(R Z6190 u82 82),Z2367,Z2367⟩,⟨Z3229,Z7172,Z3229,Z3229⟩⟩,⟨⟨(R Z590 u4 4),Z4835,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5599,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2594,Z6514,Z2594,Z2594⟩,⟨Z3437,Z7438,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z748 79),(R Z4957 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1958,(R Z5736 u106 106),Z1958,Z1958⟩,⟨(R u127 Z2849 127),Z6710,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3690,(R Z7720 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4086 u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,Z5142,Z1235,Z1235⟩,⟨Z2219,(R Z6054 u92 92),Z2219,Z2219⟩,⟨(R u63 Z3127 63),(R Z7049 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4726,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1515,(R Z5389 u86 86),Z1515,Z1515⟩,⟨(R u112 Z2492 112),(R Z6226 u82 82),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3253 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,Z4858,Z682,Z682⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5635 u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u49 Z2718 49),(R Z6559 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3495,(R Z7594 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5004 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2016,(R Z5796 u106 106),Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R Z6907 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3722,Z7757,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4263 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5170,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u36 Z2250 36),Z6094,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3190,(R Z7112 u92 92),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z446 65),Z4753,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R Z5410 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2522 49),(R Z6290 u83 83),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7251 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z707,(R Z4887 u106 106),Z707,Z707⟩,⟨Z1905,Z5672,Z1905,Z1905⟩,⟨Z2769,Z6615,Z2769,Z2769⟩,⟨Z3559,(R Z7651 u92 92),Z3559,Z3559⟩⟩,⟨⟨Z937,(R Z5031 u76 76),Z937,Z937⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5820 u106 106),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R Z2990 u26 26),(R Z6943 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3810,Z7817,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,(R Z5076 u86 86),Z1083,Z1083⟩,⟨Z2140,(R Z5850 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3057 127),(R Z6989 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z286,Z4466,Z286,Z286⟩,⟨Z1447,(R Z5322 u86 86),Z1447,Z1447⟩,⟨Z2338,Z6154,Z2338,Z2338⟩,⟨Z3217,Z7158,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z531 15),Z4804,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6446,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7351 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R Z4920 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1935 40),Z5722,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2804 u86 86),Z6686,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3637,(R Z7684 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1171,Z5124,Z1171,Z1171⟩,⟨Z2156,Z5911,Z2156,Z2156⟩,⟨Z3095,Z7030,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z331 79),(R Z4594 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1495,(R Z5365 u86 86),Z1495,Z1495⟩,⟨(R u112 Z2377 112),(R Z6198 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3235 63),(R Z7189 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4841,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,Z5605,Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6531,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z7442,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),(R Z4963 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1968,Z5741,Z1968,Z1968⟩,⟨Z2859,(R Z6889 u92 92),Z2859,Z2859⟩,⟨Z3699,(R Z7727 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),Z5147,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,Z6066,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4738 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1522 u26 26),(R Z5394 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6234 u83 83),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 Z3259 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,Z4871,Z690,Z690⟩,⟨(R u36 Z1832 36),Z5644,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2732 113),Z6567,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z7638 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5801 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2946 113),(R Z6915 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,Z7761,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4303 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5177 u106 106),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u36 Z2257 36),(R Z6102 u82 82),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3197,(R Z7116 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4761 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6330,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z7255 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z711,Z4892,Z711,Z711⟩,⟨Z1918,Z5678,Z1918,Z1918⟩,⟨Z2775,Z6623,Z2775,Z2775⟩,⟨Z3585,(R Z7658 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z1023,(R (R Z5036 u76 76) u106 106),Z1023,Z1023⟩,⟨Z2104,Z5825,Z2104,Z2104⟩,⟨Z3002,Z6960,Z3002,Z3002⟩,⟨Z3823,(R Z7837 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z5081 u86 86) u106 106),Z1093,Z1093⟩,⟨Z2144,Z5855,Z2144,Z2144⟩,⟨Z3068,Z6996,Z3068,Z3068⟩⟩,⟨⟨Z295,(R Z4486 u106 106),Z295,Z295⟩,⟨Z1469,(R Z5341 u86 86),Z1469,Z1469⟩,⟨(R Z2345 u111 111),Z6162,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3221,Z7162,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),Z4810,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5500,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6474 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z7390 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4941 u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1939 40),Z5726,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2815 63),Z6694,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3656,Z7688,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4014,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5129,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2162,(R Z5943 u116 116),Z2162,Z2162⟩,⟨Z3109,(R Z7035 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z341 79),Z4628,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,(R Z5370 u86 86),Z1500,Z1500⟩,⟨(R u112 Z2388 112),(R Z6210 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u63 Z3241 63),(R Z7193 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4848,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1811,Z5622,Z1811,Z1811⟩,⟨(R u36 Z2655 36),Z6539,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3460,(R Z7458 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R Z4983 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1972 u104 104),Z5746,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6898 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3706,Z7735,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,Z4146,Z194,Z194⟩,⟨(R u90 Z1267 90),Z5160,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2237 u111 111),Z6078,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3154 127),Z7071,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4743 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1532 90),(R (R Z5400 u86 86) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2509 49),(R Z6254 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z7236 u82 82) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,(R Z4876 u106 106),Z694,Z694⟩,⟨Z1892,Z5652,Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6587,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3528,(R Z7642 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5022 u76 76) u106 106),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5806,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u113 Z2955 113),(R Z6922 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3756,Z7765,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z262,Z4326,Z262,Z262⟩,⟨Z1356,Z5182,Z1356,Z1356⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6118,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3201,(R Z7125 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z472,Z4767,Z472,Z472⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6339 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7279 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z716,Z4897,Z716,Z716⟩,⟨Z1923,(R Z5690 u106 106),Z1923,Z1923⟩,⟨Z2779,Z6658,Z2779,Z2779⟩,⟨Z3595,(R (R Z7664 u92 92) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z1044,(R (R Z5041 u76 76) u106 106),Z1044,Z1044⟩,⟨Z2109,Z5830,Z2109,Z2109⟩,⟨(R Z3012 u106 106),(R Z6972 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3829,Z7845,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28168 ok28168)
