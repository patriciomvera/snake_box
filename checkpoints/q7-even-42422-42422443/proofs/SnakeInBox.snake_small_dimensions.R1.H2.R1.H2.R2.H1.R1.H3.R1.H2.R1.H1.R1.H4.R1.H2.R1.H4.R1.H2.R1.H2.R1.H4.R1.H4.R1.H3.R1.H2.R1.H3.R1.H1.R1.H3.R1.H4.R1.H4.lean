import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s31976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 1098986069003108388) (lf 57349)) (node (lf 61026049810471) (lf 1008892084881096732) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 8855446074954330406990) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 990910671653404760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 89619861667856) (lf 972875381953134642) (lf 1138699)) (node (lf 532533) (lf 981897974504865832) (lf 532533) (lf 532533)) (node (lf 66526963769429) (lf 122604673957896) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 7453286321284087955464) (lf 16577650871) (lf 16577650871))) (node (node (lf 450583) (lf 783705503087001616) (lf 1044953867785797712) (lf 450583)) (node (lf 125357748953282) (lf 8265042163909842763828) (lf 125357748953282) (lf 125357748953282)) (node (lf 1135030266232520860) (lf 1044940126843371540) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 134148203511820) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 1134986279256752144) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 8043708263219759530048) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 122608700489796) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 7748380189865518874644) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1098993765584617508) (lf 1335435)) (node (lf 1466419) (lf 900815587817930792) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1117015860944044116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 134155384815724) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 105564055535656) (lf 945863679390908484) (lf 9731956875)) (node (lf 138001260109979) (lf 1135026961187029032) (lf 138001260109979) (lf 138001260109979)) (node (lf 136354476007638) (lf 12818087948) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812360920) (lf 7969885227341442498568) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 729097) (lf 8855220860888101011472) (lf 990910672525819992) (lf 729097)) (node (lf 118210990497927) (lf 8265123228703135580212) (lf 118210990497927) (lf 118210990497927)) (node (lf 106389051217826615441096736) (lf 14965932068) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034785) (lf 990899676335603724) (lf 8658034785) (lf 8658034785))) (node (node (lf 270353) (lf 810733698323644444) (lf 270353) (lf 270353)) (node (lf 7315529803) (lf 8265123235300205346880) (lf 7315529803) (lf 7315529803)) (node (lf 62129453998121) (lf 1004413780866187334) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 891794095449096212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 882796793678037030) (lf 13221666949)) (node (lf 29140480991253) (lf 837769590141796392) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 9150666044325327929434) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 7231790284410349322248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170760) (lf 864790088998453300) (lf 9003002007648207601732) (lf 87970662170760)) (node (lf 16980123805) (lf 9298023799943902789678) (lf 16980123805) (lf 16980123805)) (node (lf 138003407855771) (lf 115461539381260) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 945830695786921992) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944730714125) (lf 8264961079325340647440) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745223) (lf 9298023804341949300790) (lf 57730333745223) (lf 57730333745223)) (node (lf 942115) (lf 972868785353195558) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 118753162035212) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 9297942725255005323292) (lf 1368227) (lf 1368227)) (node (lf 7315628045) (lf 981894675970031688) (lf 7315628045) (lf 7315628045)) (node (lf 1117024664621465828) (lf 972888576562495562) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391803) (lf 8117540251321749930004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 118753162035242) (lf 13356032135)) (node (lf 135801968418983) (lf 927847081589604392) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 666607518017028104) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1044909887320260616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946329107) (lf 117658683621460) (lf 1044943972449714246) (lf 1946329107)) (node (lf 1441222253865320480) (lf 837768492375031860) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6510321749) (lf 122605478903828) (lf 6510321749) (lf 6510321749)) (node (lf 17249050869) (lf 945837291111350284) (lf 17249050869) (lf 17249050869))) (node (node (lf 990879889489084564) (lf 8265042144118633463824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125765) (lf 864793388674187322) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 1004418177570586674) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 127550597431308) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981061849222) (lf 8265006121918684200988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965263) (lf 9150666034429723279432) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 127556167467088) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 1098969576328445988) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 111056043720740) (lf 155659)) (node (lf 16040452239) (lf 8043744272225569259548) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 9298239990318203011150) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 118754504335448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 1098976173398556722) (lf 13624270987)) (node (lf 532521) (lf 1135020364117164072) (lf 532521) (lf 532521)) (node (lf 8120901717) (lf 972852292678778888) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077785) (lf 8560090965708674318344) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 864770297587630096) (lf 120953527566416) (lf 14429642899)) (node (lf 125357547602052) (lf 927840484922605620) (lf 125357547602052) (lf 125357547602052)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 91264834125836) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 9150548910053085855760) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 9298086860234290741312) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040927463) (lf 972885278027612228) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 801722102901522452) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3473761) (lf 1044956066809085988) (lf 872488965)) (node (lf 102816619602099) (lf 1008901980485435432) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 8855419057754612645974) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 882780298318807048) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 131952334995496) (lf 107759387934788) (lf 13892706439)) (node (lf 16980123835) (lf 1117024657037197352) (lf 16980123835) (lf 16980123835)) (node (lf 1794139) (lf 122606686879756) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186392) (lf 909801896888844296) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3959644179) (lf 6862999522521609830416) (lf 1044956067077619804) (lf 3959644179)) (node (lf 7896134315035445444742) (lf 9150593965840568942644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345474265) (lf 122610311200804) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657838145) (lf 108857020432396) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830161) (lf 963856087935942684) (lf 6509830161) (lf 6509830161)) (node (lf 7315628107) (lf 9298167925027583557696) (lf 7315628107) (lf 7315628107)) (node (lf 108807456308923179341512744) (lf 1004418178912763974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440943) (lf 909808495837659156) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 945847186716491814) (lf 4764803079)) (node (lf 7852171301) (lf 100061195714600) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 9298276037806919712880) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 8117233999950018412552) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422740499) (lf 1008906383028650038) (lf 909835981749305414) (lf 3422740499)) (node (lf 2072733) (lf 9150593962542034059310) (lf 2072733) (lf 2072733)) (node (lf 9224371956933029609626) (lf 118753631862796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 972852293551194120) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 7600923328666862616592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729796874309) (lf 8265042165009354391606) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 122606687453222) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 134148203872268) (lf 3293443) (lf 3293443))) (node (node (lf 10773348921001831055364) (lf 810733700471226396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929432590) (lf 1135017065582329928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621449416) (lf 1044957722653294666) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408193) (lf 990873289130475540) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 7305793456577180106802) (lf 4899086345)) (node (lf 1107989974220062870) (lf 1008911876090232872) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 1004393985495842824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 747672310303211528) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704687637) (lf 1008926174237950042) (lf 972888576092667978) (lf 5704687637)) (node (lf 565315) (lf 7379562419573154644020) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 882810540257738772) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 81371108376588) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 927820693713305616) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 9298023806540972556346) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 105015306715186) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 801722100888141844) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241189) (lf 900805693018800156) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523123217) (lf 981897974504915022) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210991) (lf 14966161488) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 97861903990820) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 118753162035236) (lf 1106053)) (node (lf 1433745) (lf 9298122869240100470812) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 1080981565829988436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 120953527591004) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1140957189) (lf 783715955829489692) (lf 891820483728162884) (lf 1140957189)) (node (lf 11511308769138041061416) (lf 131948912214056) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 8120901705) (lf 1044909887320743944) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 7748515291257270468616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 963870385950048390) (lf 1008885487810969616) (lf 134148204101712) (lf 963870385950048390)) (node (lf 98531217821735768226848834) (lf 1008905279020630068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 778319) (lf 122607492284452) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 1044932977064558604) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 9150566924451595370512) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 1080969471202066496) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911047) (lf 1044942872669577284) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1099005860212703268) (lf 1409392645)) (node (lf 8929061901273753084066) (lf 837768490630152232) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 9150593984532266614870) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 945830694041518088) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 819750800632234030) (lf 945863681135755332) (lf 44531361882121)) (node (lf 1532061) (lf 810743596075876398) (lf 1532061) (lf 1532061)) (node (lf 121510733439179) (lf 122608700391436) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 972852292208951304) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 810727103401459728) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191840) (lf 14966161444) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050817) (lf 108858899480588) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813457) (lf 1116978477548240924) (lf 15100813457) (lf 15100813457)) (node (lf 7315529797) (lf 927851480038883400) (lf 7315529797) (lf 7315529797)) (node (lf 136905372803303) (lf 1044943972181205062) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 1044916484390387732) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1098969576328790054) (lf 9597689991)) (node (lf 16443154611) (lf 1116992771199516712) (lf 16443154611) (lf 16443154611)) (node (lf 48934106587207) (lf 107764958093380) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 747672307484622856) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 109956800512035) (lf 1044943972181082182) (lf 12013707411)) (node (lf 516155) (lf 9298276001523035996206) (lf 516155) (lf 516155)) (node (lf 6510321755) (lf 127556167467020) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227619436) (lf 1044909887589253128) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875768844) (lf 8265006115321614434320) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729259970569) (lf 8855364996966898057270) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 122608700391466) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 115455969345548) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 9297969746852769595420) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 9298122893429356281928) (lf 131405532684431) (lf 131405532684431)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 1098959680724369428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 7453376416366379712562) (lf 110510650499207)) (node (lf 450613) (lf 927851479636181032) (lf 450613) (lf 450613)) (node (lf 9076798001593970114710) (lf 882780300131205128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 9002758780282980319240) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626117) (lf 1117015863829921888) (lf 972888577434910794) (lf 99516339626117)) (node (lf 1614019) (lf 8043645206227906461748) (lf 1614019) (lf 1614019)) (node (lf 68725718556701) (lf 909808494965243924) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 107756703219724) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 8855364976076177129488) (lf 188431) (lf 188431)) (node (lf 128106595131529) (lf 7600959383852160712768) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 891820491177246788) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 972858889278357524) (lf 3326229) (lf 3326229))) (node (node (lf 2751766537) (lf 9150485866255372320796) (lf 2751766537) (lf 2751766537)) (node (lf 6510223433) (lf 8043744299713359953998) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 1004421478253002834) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 97863783039012) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 134148203872292) (lf 1138823)) (node (lf 1974465) (lf 9150666010240467468316) (lf 1974465) (lf 1974465)) (node (lf 1089990970954113218) (lf 1080983764853276756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541480) (lf 127550597431391) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 98966985670696) (lf 9002902928456405270596) (lf 3154255887)) (node (lf 11585104751532957909018) (lf 1080981565829988392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136903762043081) (lf 1099000913752653832) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283625) (lf 882780301003620360) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 172041) (lf 6641611572038928285712) (lf 9003002015344788996178) (lf 172041)) (node (lf 118211393167559) (lf 8043744285419708792884) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827023) (lf 122608834625572) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 909834881834975244) (lf 8658067569) (lf 8658067569))) (node (node (lf 270365) (lf 9298167898639304491024) (lf 270365) (lf 270365)) (node (lf 1053962173196812426) (lf 8265105220901695832128) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 122608700719172) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 8117450179329202356244) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 9002812839971183280166) (lf 4630683653)) (node (lf 1482805) (lf 1008905279020367912) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 9298276023513268551766) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 74774038544392) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728584) (lf 1116988376039227438) (lf 972885278900027460) (lf 10035389081661512728584)) (node (lf 12953493661) (lf 7084387489496965791790) (lf 12953493661) (lf 12953493661)) (node (lf 121510733373595) (lf 5369225228) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1098953083654373384) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 8855247882485865283600) (lf 14698111115) (lf 14698111115)) (node (lf 40136939708425) (lf 8043645207327418089526) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 1004411579695415334) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 972888576092618764) (lf 17248952545) (lf 17248952545))) (node (node (lf 303139) (lf 7084333436405832597532) (lf 303139) (lf 303139)) (node (lf 7315529741) (lf 8855365006862502707272) (lf 7315529741) (lf 7315529741)) (node (lf 132506789388489) (lf 1099000917913403462) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 8117513229723985657876) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 1098969576329019430) (lf 11208351879)) (node (lf 1499191) (lf 102260219002920) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 127556167467103) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 74772159692808) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 1008919577168183374) (lf 945864780647383110) (lf 12013756563)) (node (lf 1564859) (lf 8264961099116549947444) (lf 1564859) (lf 1564859)) (node (lf 68725718605909) (lf 7248535564) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 882786895388639244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813397) (lf 7600959357463881646096) (lf 10805813397) (lf 10805813397)) (node (lf 57730333745161) (lf 8265123229802647207990) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 118754504278028) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 7600923335263932383260) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 9298140907827865796680) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727060930667) (lf 118753631862864) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 972868784883023908) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 909824986633027634) (lf 900799099506311300)) (node (lf 8120705079) (lf 1080973869248479272) (lf 8120705079) (lf 8120705079)) (node (lf 6510288983) (lf 1004411577682149384) (lf 6510288983) (lf 6510288983)) (node (lf 16577880279) (lf 972852292208640008) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966046916740) (lf 6862891436130552741904) (lf 1044950569250865232) (lf 98966046916740)) (node (lf 1613893) (lf 9298023803242437673012) (lf 1613893) (lf 1613893)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 118753161674764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 981863889644453904) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 8855337980866691924032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 1004413780731969604) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 1098959680723779604) (lf 3375389) (lf 3375389))) (node (node (lf 10994736874783047434250) (lf 8043708243428550230044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223377) (lf 9298122896727891165262) (lf 6510223377) (lf 6510223377)) (node (lf 16040943791) (lf 115461539594322) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 945863679390810148) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 108857020432420) (lf 155653)) (node (lf 11142328850567594819598) (lf 1080949679992766492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 9150593980134220103758) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1004423677678944344) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 819744752043212816) (lf 990889780731052082) (lf 2885787659)) (node (lf 8120705077) (lf 1008919572671741992) (lf 8120705077) (lf 8120705077)) (node (lf 6510288981) (lf 945860934235734024) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 801715505831755784) (lf 2039929) (lf 2039929))) (node (node (lf 712727) (lf 810727101253877776) (lf 118754504278096) (lf 712727)) (node (lf 109964384813188) (lf 8855337974269622157364) (lf 109964384813188) (lf 109964384813188)) (node (lf 1135030266232520860) (lf 1044916484390510612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 801731996492808204) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 8043744265628499492880) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 8265069192104676802624) (lf 6107553867) (lf 6107553867)) (node (lf 7047274535) (lf 945863686705791044) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 8560036929110215540756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1044953867785797668) (lf 1335443)) (node (lf 32439284441139) (lf 927837185984806952) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 1135030259721961556) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 666607512983797768) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 105557613084712) (lf 972885277557784644) (lf 9731956871)) (node (lf 1126004372998078618) (lf 1080987063388209192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354006221000) (lf 6375637004) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284712) (lf 8560181037701221892104) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330573015638220111880) (lf 9150368766067990708240) (lf 1044953868054364248) (lf 10330573015638220111880)) (node (lf 127008023109831) (lf 8855419039062914973748) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194929471084095537184) (lf 115455096930340) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 1044942872669356044) (lf 8658034753) (lf 8658034753))) (node (node (lf 532513) (lf 864776894657396764) (lf 532513) (lf 532513)) (node (lf 5436432397) (lf 9150566950839874437184) (lf 5436432397) (lf 5436432397)) (node (lf 66527500509225) (lf 108864469598278) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 891794097328144404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 107762072748165) (lf 3342697) (lf 9002893904764476096550) (lf 107762072748165)) (node (lf 64324987412517) (lf 864791188308672552) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 9298239996915272777818) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 7453151213295266594824) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1044942872938086468) (lf 1204243)) (node (lf 1482909) (lf 9150485876150976970798) (lf 1482909) (lf 1482909)) (node (lf 9224371956933029675210) (lf 115455096930316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 9002956938666584981512) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 7084387473004291375120) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 7600959378354602573878) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 1004421475300212774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 120952453726220) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 6715425576528734748700) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1008916274136907848) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 1004421477716131914) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 8560262109091584475156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3375481) (lf 120952453726250) (lf 1122313)) (node (lf 855784546461073558) (lf 105558753935400) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118211661586583) (lf 1004384089891045384) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 74774038741000) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704425491) (lf 123156241842260) (lf 9003056051943247773766) (lf 5704425491)) (node (lf 1581217) (lf 8264979113515059462196) (lf 1581217) (lf 1581217)) (node (lf 68725987057749) (lf 1004393986301149204) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050845) (lf 972858889278226444) (lf 17249050845) (lf 17249050845))) (node (node (lf 270363) (lf 8855337954478412857360) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 8265006138411358617658) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 972875382422962226) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 1099005860212703244) (lf 3440913) (lf 3440913))) (node (node (lf 8486322024707295297670) (lf 8855301932278463594524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465169) (lf 9298239987019668127816) (lf 5436465169) (lf 5436465169)) (node (lf 7584211051) (lf 127550328922192) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 5369053220) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 972888576092618788) (lf 286739)) (node (lf 131403384938639) (lf 8265105201110486532124) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 9298276019115222040654) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323242088) (lf 122610042896472) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 1080943082922860560) (lf 8117540267814424346674) (lf 13624369291)) (node (lf 8120705065) (lf 117653516222504) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769417) (lf 1004421473286946824) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131113) (lf 9002812823478508863496) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159239) (lf 900799095143464976) (lf 1098999263142838352) (lf 12282159239)) (node (lf 1630279) (lf 8265069185507607035956) (lf 1630279) (lf 1630279)) (node (lf 794719) (lf 122606686879780) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 1044926379994693644) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 9298122862643030704144) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 963875879145603136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 1004421477313478724) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 8560090972305744085012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 120953527566372) (lf 1409359877)) (node (lf 100617462112403) (lf 1116988373152940072) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995625029) (lf 9150566962934502342742) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 891787497707765768) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 136350381572136) (lf 1098986069003206724) (lf 13892968591)) (node (lf 1532085) (lf 1135039055815114792) (lf 1532085) (lf 1532085)) (node (lf 51133398278219) (lf 97862910623756) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410180968664) (lf 8560199052099731406856) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 6107389979) (lf 7084360451406527102992) (lf 1098999263142969436) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961569) (lf 127556167467044) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050873) (lf 945864778902454284) (lf 17249050873) (lf 17249050873))) (node (node (lf 6510092321) (lf 981870486713860124) (lf 6510092321) (lf 6510092321)) (node (lf 6241738765) (lf 9150666030031676768320) (lf 6241738765) (lf 6241738765)) (node (lf 108807751456828358694338600) (lf 972886377539240006) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 945837291111841812) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 972868784883367974) (lf 2617434119)) (node (lf 7852171285) (lf 981884780365135912) (lf 7852171285) (lf 7852171285)) (node (lf 102762089264516544363790356) (lf 12818571276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389300) (lf 8559955857719852957704) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 1080963977066709046) (lf 945864778902536262) (lf 5570453523)) (node (lf 1135012671697354908) (lf 9298167915131978907694) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9224371956382669815962) (lf 122610042732556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 8560280116893024223240) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164982626875818004) (lf 864770298930003984) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120437257) (lf 8855337975369133785142) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 1099000915765919782) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 972892974139195404) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 8264952078723155656732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532717255) (lf 8043744296414825070664) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925227) (lf 111063493083210) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 9003001981259928535060) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 882803388868755506) (lf 40134926016521)) (node (lf 9076653868811560468630) (lf 1080969471201902632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 105012487602184) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982748852) (lf 7969741112153366380552) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801187861) (lf 1008926176385433690) (lf 1044946171204337738) (lf 46732801187861)) (node (lf 581699) (lf 7600923348458071916596) (lf 581699) (lf 581699)) (node (lf 68725987057693) (lf 882786897200971796) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1098959680723648524) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 7896134284241535614992) (lf 221199) (lf 221199)) (node (lf 128106595147913) (lf 8855337977568157040698) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 97863783407666) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 882786895388770324) (lf 3178773) (lf 3178773))) (node (node (lf 2751782921) (lf 7896107269240841109532) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192783) (lf 1008919572671791182) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960527) (lf 134148203995216) (lf 7449960527) (lf 7449960527)) (node (lf 3457353) (lf 972875381952888868) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 120952453726244) (lf 1138821)) (node (lf 1974447) (lf 8265123215508996046876) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222074355730) (lf 1117010363385823316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132188991568) (lf 122610311331932) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1946296333) (lf 819744752848519196) (lf 7748524331441874059332) (lf 1946296333)) (node (lf 1531963) (lf 136347495596072) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173128) (lf 105012488142856) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554793) (lf 7969876220142187741192) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 188437) (lf 1080943082922639376) (lf 972892975481421906) (lf 188437)) (node (lf 98530627489893313900199942) (lf 1080962874132299828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 107764957872164) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 97863783038988) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 9298140877041540218896) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 1116998268757901376) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 1044957722250641476) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 882786896194338836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 134148204101668) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 864790088797028392) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 9298167937122211463254) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 972852292208394248) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 837765199141748782) (lf 9002956971651933814852) (lf 10035172900632860393480)) (node (lf 2072763) (lf 8264952088618760306734) (lf 2072763) (lf 2072763)) (node (lf 138003542139091) (lf 108858027065356) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 990866690986868744) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 7896017190651223769104) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453701) (lf 7084387493895012302902) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564941984) (lf 134155384815652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 1098987168514752524) (lf 17249018097) (lf 17249018097))) (node (node (lf 15101075617) (lf 1134992876326158364) (lf 15101075617) (lf 15101075617)) (node (lf 5436383245) (lf 7896134315027861192776) (lf 5436383245) (lf 5436383245)) (node (lf 132506789404873) (lf 108864469827654) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195187) (lf 81371108868116) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 9002956955159259398182) (lf 10134560903)) (node (lf 134702322573461) (lf 1135007169977434152) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 115461539487826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187076642734132) (lf 801715503818375176) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 981894680869027912) (lf 108858899562566) (lf 14161191059)) (node (lf 516151) (lf 7084369478396991160372) (lf 516151) (lf 516151)) (node (lf 68725987057755) (lf 127550328922124) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 9003056017858387312648) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361557) (lf 8855301925681393827856) (lf 10537361557) (lf 10537361557)) (node (lf 57730333810761) (lf 9150512902146787754038) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892515) (lf 122609103093802) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1098993765584617484) (lf 3211529) (lf 3211529))) (node (node (lf 56628003266567) (lf 7084369465202851627036) (lf 56628003266567) (lf 56628003266567)) (node (lf 1071978770998051014) (lf 8265123239698251857992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943819) (lf 115455096930384) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 801731996492808228) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 891810588123512882) (lf 110510650499205)) (node (lf 8120623157) (lf 109956800512040) (lf 8120623157) (lf 8120623157)) (node (lf 1777753) (lf 1004410478170505224) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 882780298319052808) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 1117024659922944112) (lf 1044946171472969802) (lf 810733704834072708)) (node (lf 1630403) (lf 8265006135112823734324) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 1004413777510744084) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 111055640756236) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 9150512881256066826256) (lf 778263) (lf 778263)) (node (lf 128107668906121) (lf 900825484228100160) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 891820484734795844) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 990873288056274964) (lf 3408153) (lf 3408153))) (node (node (lf 7046766629) (lf 9298059818845317169180) (lf 7046766629) (lf 7046766629)) (node (lf 7583965257) (lf 8265105228598277226574) (lf 7583965257) (lf 7583965257)) (node (lf 16175194319) (lf 990907373118521426) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 891820483057057828) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 972892974139195428) (lf 1204359)) (node (lf 1974417) (lf 9298275991627431346204) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 1117012562409111636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1990771) (lf 127558314983528) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 100066497314856) (lf 909834882237677636) (lf 5301739535)) (node (lf 11585104751532957843482) (lf 1117010363385823272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930377) (lf 105013292728332) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956283609) (lf 9002893888271801679880) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5972860937) (lf 6862972500923845558288) (lf 1044950569519480914) (lf 5972860937)) (node (lf 127007486189767) (lf 8265105214304626065460) (lf 127007486189767) (lf 127007486189767)) (node (lf 1843297) (lf 111063492804644) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 107757508788236) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830097) (lf 9150666003643397701648) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 1098986074036666436) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 8560172037099036901396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 882796791798988838) (lf 4630814725)) (node (lf 3557187621) (lf 1080962874132037672) (lf 3557187621) (lf 3557187621)) (node (lf 51133264076821) (lf 8855446081551400173658) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 1098953083653816328) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512712200) (lf 1135002774548742190) (lf 9002983993249698086980) (lf 10035389081661512712200)) (node (lf 16980123829) (lf 864786791604420654) (lf 16980123829) (lf 16980123829)) (node (lf 138003542139035) (lf 12818448396) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 7969939270536971042824) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 9150395787665754980368) (lf 14698373275) (lf 14698373275)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 876647) (lf 1004413778718703654) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 1044946171204288524) (lf 17248952513) (lf 17248952513))) (node (node (lf 319523) (lf 8264925057125391384604) (lf 319523) (lf 319523)) (node (lf 7315628101) (lf 9150512912042392404040) (lf 7315628101) (lf 7315628101)) (node (lf 136904835899593) (lf 111057050402890) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 8560235087493820203028) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 107757508788266) (lf 13355835527)) (node (lf 3691405351) (lf 1080966172666970152) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748119) (lf 12818677855) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 945830694041714696) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 1008919579315667022) (lf 8560262136579375169606) (lf 14161240211)) (node (lf 1564855) (lf 8855256909476329340980) (lf 1564855) (lf 1564855)) (node (lf 51133398294557) (lf 14966161420) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599029) (lf 891794094777597964) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506840682645) (lf 900799095949033488) (lf 121506840682645) (lf 121506840682645)) (node (lf 99135164195684672269221896) (lf 8855446061760190873654) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 882803389875388466) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 1098997064119549964) (lf 3244301) (lf 3244301))) (node (node (lf 819750800901554310) (lf 864776895999770652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 8855446071655795523656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194667) (lf 122610042732624) (lf 7584194667) (lf 7584194667)) (node (lf 3342661) (lf 990883183660941348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 7969903264829696196658) (lf 109960357789828)) (node (lf 450601) (lf 1117002666804314152) (lf 450601) (lf 450601)) (node (lf 5973401673) (lf 909832137216704520) (lf 5973401673) (lf 5973401673)) (node (lf 16577880247) (lf 1044909887320309768) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 7084252365015470014480) (lf 115455969345616) (lf 810733704834072708)) (node (lf 5704851525) (lf 7600959377255090946100) (lf 5704851525) (lf 5704851525)) (node (lf 139103322218653) (lf 972858889748545556) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 120952453365772) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1008885487811330064) (lf 1319063) (lf 1319063)) (node (lf 8560262138234951729288) (lf 9150485886046581620800) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 107757508788287) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 6567788569145960087572) (lf 3391773) (lf 3391773))) (node (node (lf 10994736881380117200906) (lf 8265069172313467502620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965201) (lf 8265123242996786741326) (lf 7583965201) (lf 7583965201)) (node (lf 16040911055) (lf 115455969452114) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 990899676335603748) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 972886377069330468) (lf 286725)) (node (lf 11745419407) (lf 1116978477548601372) (lf 11745419407) (lf 11745419407)) (node (lf 101553901350691461298454544) (lf 9298167932724164952142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946281) (lf 1044953867785855064) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 89619862028304) (lf 1044932977064804402) (lf 5033271307)) (node (lf 434217) (lf 1080977167783411752) (lf 434217) (lf 434217)) (node (lf 66526426865737) (lf 945830694914506760) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440393833) (lf 7748434226463977652232) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838659591) (lf 819734300642836496) (lf 1098997064119550032) (lf 5838659591)) (node (lf 1026930679425286276) (lf 9150485879449511854132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138553297944732) (lf 81371108990996) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 882796790993436684) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 8265105194513416765456) (lf 1269903) (lf 1269903)) (node (lf 7181295691) (lf 8855365002464456196160) (lf 7181295691) (lf 7181295691)) (node (lf 7986798631) (lf 945863680263340100) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 9002758786880050085908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 118754504278052) (lf 7158066364012550996100)) (node (lf 92487031319406406334308386) (lf 95663149137960) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369477) (lf 1117024657037197396) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896947) (lf 74769206706184) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 10939433000) (lf 990899676335702084) (lf 13892722831)) (node (lf 1581243) (lf 1117015860944044072) (lf 1581243) (lf 1581243)) (node (lf 1117015867454570696) (lf 14965571596) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410315284696) (lf 891787500258377736) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959660571) (lf 9297942718657935556624) (lf 9003056061838852423768) (lf 3959660571)) (node (lf 118211393151111) (lf 9150566944242804670516) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194929471084095471648) (lf 122609640030244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 107759387836428) (lf 8657969249) (lf 8657969249))) (node (node (lf 794657) (lf 900805692213231644) (lf 794657) (lf 794657)) (node (lf 7315480645) (lf 8855446067257749012544) (lf 7315480645) (lf 7315480645)) (node (lf 108807751488355205487820872) (lf 108858027147334) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162411) (lf 909808493958610964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3244397) (lf 891803991053746214) (lf 1105927)) (node (lf 64324987412501) (lf 900819985864507432) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 9150666047623862812768) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 666607517010395144) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 864791194952532022) (lf 9003056050843736145988) (lf 3422724115)) (node (lf 2072757) (lf 8265123225404600696878) (lf 2072757) (lf 2072757)) (node (lf 8191345281055680184474) (lf 122609640030220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 8117540244724680163336) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 8855274904083629555728) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 900819986669961270) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1044926379995160614) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 127550328799244) (lf 3219847) (lf 3219847))) (node (node (lf 10773132748219717271556) (lf 7084360458003596869660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535523139655) (lf 1080973869248577608) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117020816129425608) (lf 1004423676739420234) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 972858890620960788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537159) (lf 3449251) (lf 127550328799274) (lf 2751537159)) (node (lf 1107989974220161190) (lf 963875879145439272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116164759) (lf 105012487553032) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863540) (lf 1098953083654012936) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3557007381) (lf 1008923975214694486) (lf 1098987168515063878) (lf 3557007381)) (node (lf 2105537) (lf 8855274923874838855732) (lf 2105537) (lf 2105537)) (node (lf 53332555767837) (lf 122605478952980) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549853) (lf 990873288056143884) (lf 16980549853) (lf 16980549853))) (node (node (lf 270351) (lf 9150485859658302554128) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 8855301948771138011194) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 134148204101644) (lf 3457297) (lf 3457297))) (node (node (lf 2751782949) (lf 9150449837458353291292) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412361) (lf 9298276015816687157320) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 12818677840) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 882803388063301668) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3473751) (lf 111057922768932) (lf 548883)) (node (lf 1071961176664227982) (lf 8855401011470265925660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 981902372551442516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577312605488510992464) (lf 1044956066809110620) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 111061010333835) (lf 1116982327450206224) (lf 9003056040948131495986) (lf 111061010333835)) (node (lf 991297) (lf 119852807913512) (lf 991297) (lf 991297)) (node (lf 6510288969) (lf 990896930509520904) (lf 6510288969) (lf 6510288969)) (node (lf 8121131097) (lf 7305793433487435923464) (lf 8121131097) (lf 8121131097))) (node (node (lf 14429642887) (lf 927820693310341136) (lf 127550597431376) (lf 14429642887)) (node (lf 47834058006599) (lf 8855364995867386429492) (lf 47834058006599) (lf 47834058006599)) (node (lf 778331) (lf 12818137124) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 91266713174028) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 8265123208911926280208) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 981890277923520576) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 990899676537126980) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 801722104780570644) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1098999263142838308) (lf 2483101701)) (node (lf 133602945179827) (lf 1135002771930857512) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 9298140915524447191126) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 909801896485683208) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 138549404860456) (lf 7969939303522319876164) (lf 7600842263877932630150)) (node (lf 12550840477) (lf 1135043453861691432) (lf 12550840477) (lf 12550840477)) (node (lf 104576584825608357357961242) (lf 107764957872140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 909801898767892488) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 7379508356586416799760) (lf 1099005860212736104) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942040) (lf 12818677796) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050865) (lf 990900775847247884) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813393) (lf 1008892084880736284) (lf 10805813393) (lf 10805813393)) (node (lf 7315480589) (lf 9298239982621621616704) (lf 7315480589) (lf 7315480589)) (node (lf 108807751488355205487591464) (lf 1004421477447696454) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506479) (lf 972858889278717972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 1044926379995037734) (lf 4765048839)) (node (lf 64324987297813) (lf 1008906378532012072) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 105013293342740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187077582258228) (lf 666607518889443336) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 972886377069412422) (lf 10134659219)) (node (lf 1564735) (lf 9150666020136072118318) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 120952655151116) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 990866692060708872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875817996) (lf 7896071233846752313360) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57730333745221) (lf 8043708257722201391158) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 107764957872170) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 990907372917112844) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 8855247889082935050268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813078204559) (lf 8265105225299742343240) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742795) (lf 111057922941002) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 1044916484659019796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 8560172053591711318066) (lf 4899282953)) (node (lf 4362526773) (lf 1116998268757737512) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061571222) (lf 860285394489851912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 1080983768276009050) (lf 111057922818122) (lf 83418980840616371454885892)) (node (lf 614467) (lf 864790090139303988) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 891794096455729172) (lf 8389369941) (lf 8389369941)) (node (lf 1056863) (lf 91262015537164) (lf 1056863) (lf 1056863))) (node (node (lf 516123) (lf 8043708236831480463376) (lf 516123) (lf 516123)) (node (lf 128107668906181) (lf 1008908577555513402) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 122607492759602) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 81369229459476) (lf 3277077) (lf 3277077))) (node (node (lf 7046766631) (lf 8265042150715703230492) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412305) (lf 1080977167783460942) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 134155384815696) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 990889780730806308) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 127550328799268) (lf 1204357)) (node (lf 12953444497) (lf 9298140883638609985564) (lf 12953444497) (lf 12953444497)) (node (lf 133605361377491) (lf 1135024762163740756) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887580933094851559428) (lf 1008895937198424092) (lf 7969885260326791331908) (lf 9887580933094851559428)) (node (lf 32439015923739) (lf 138546787287080) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509769) (lf 74774039224328) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775554777) (lf 8117450172732132589576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 188425) (lf 1116971880478474256) (lf 9002984000946279481426) (lf 188425)) (node (lf 98531217785703672605851654) (lf 1116991671688134708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827035) (lf 107758515421220) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 1098976173398310924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 8855446040869469945872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 1135012667535818816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 107764958199876) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7748515297854340235284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 801731998506172454) (lf 4630618117)) (node (lf 8929061900174174208146) (lf 900818886352863272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 9150666042126304673878) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 990866690986311688) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389073414974177288) (lf 864786796906020910) (lf 8117540277710028996676) (lf 10035389073414974177288)) (node (lf 16980074653) (lf 8855247898978539700270) (lf 16980074653) (lf 16980074653)) (node (lf 121510733439131) (lf 122608834625548) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 1044909887320621064) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 8043591143241168617488) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 7379562420672666271798) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564909216) (lf 882796792805621798) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018081) (lf 111056043720716) (lf 17249018081) (lf 17249018081))) (node (node (lf 1008911880453062800) (lf 6641611578635998052380) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7315628113) (lf 8043708267617806041160) (lf 7315628113) (lf 7315628113)) (node (lf 136904835915977) (lf 108858899685446) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277107) (lf 1098959680724140052) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 1044926380263669798) (lf 11208302727)) (node (lf 16443154581) (lf 864793387331960872) (lf 16443154581) (lf 16443154581)) (node (lf 103367511432038939215052822) (lf 118760074371160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 882780298319003656) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1008916278633300040) (lf 1098987168514834502) (lf 12013723795)) (node (lf 516143) (lf 7379517383576880857140) (lf 516143) (lf 516143)) (node (lf 53332555816989) (lf 127558314950668) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 1098953083654602760) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572230805) (lf 9150449830861283524624) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933703852041) (lf 1008906378532257846) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 118753631862826) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 990910671452045324) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 7896026204447548293148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999912930287337614) (lf 8855419050058031251528) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250187) (lf 122609640030288) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 882796790993436708) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 8117459203021131530290) (lf 79174032212100)) (node (lf 4362526761) (lf 963880277192015912) (lf 4362526761) (lf 4362526761)) (node (lf 66526426882133) (lf 891817738707189768) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 74772159741960) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 702640709391581200) (lf 972892974139195472) (lf 85771907383428)) (node (lf 1663171) (lf 8855301945472603127860) (lf 1663171) (lf 1663171)) (node (lf 139103322218715) (lf 105013293219860) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 5369004044) (lf 974959) (lf 974959))) (node (node (lf 778255) (lf 9298086833846011674640) (lf 778255) (lf 778255)) (node (lf 1044953874296258756) (lf 8043681241621995257920) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443580645) (lf 1004411581708681284) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 1044916484390027284) (lf 3424537) (lf 3424537))) (node (node (lf 57727112224777) (lf 927827290783072284) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 8855401038958056620110) (lf 5436416017) (lf 5436416017)) (node (lf 16175194287) (lf 1044950575089516626) (lf 16175194287) (lf 16175194287)) (node (lf 3539279) (lf 909834881834975268) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 990907372917112868) (lf 1335431)) (node (lf 16174817425) (lf 810743593928343592) (lf 16174817425) (lf 16174817425)) (node (lf 1089988771729391762) (lf 1135026961187029076) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 1099005865245966440) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239495) (lf 102265520603176) (lf 8560199085085080240196) (lf 3154239495)) (node (lf 12550824091) (lf 1008926169741606952) (lf 12550824091) (lf 12550824091)) (node (lf 1117015867454570696) (lf 81370235961356) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238745) (lf 891787498379329544) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 729109) (lf 7084333429808762830864) (lf 1098993765584830546) (lf 729109)) (node (lf 113812943986823) (lf 8855401024664405458996) (lf 113812943986823) (lf 113812943986823)) (node (lf 53332555800657) (lf 122609103093796) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 945863679390810124) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346525) (lf 9298239956233342550032) (lf 4362346525) (lf 4362346525)) (node (lf 5436432453) (lf 9150548936441364922432) (lf 5436432453) (lf 5436432453)) (node (lf 66528037642313) (lf 1099000917779185732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 882786898073387028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 7748515307749944885286) (lf 10000343173)) (node (lf 3557187605) (lf 1116991671687872552) (lf 3557187605) (lf 3557187605)) (node (lf 64327403610181) (lf 9150593986731289870426) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159701) (lf 666607514057605128) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956873) (lf 819754099167117364) (lf 8560280149878373056580) (lf 9731956873)) (node (lf 1581213) (lf 8855301942174068244526) (lf 1581213) (lf 1581213)) (node (lf 138003407855819) (lf 6375997452) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 8117513223126915891208) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 9297969740255699828752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874311) (lf 8855301946572114755638) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 105014501179430) (lf 942183) (lf 942183)) (node (lf 17248821441) (lf 111057922768908) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 8855220867485170778140) (lf 352291) (lf 352291)) (node (lf 6241689613) (lf 9298086864632337252424) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803273) (lf 122609103142986) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 945837292856688660) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 1044942872669356074) (lf 11208417415)) (node (lf 65424633258023) (lf 1116994970222805032) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 74773166129160) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 972852292208590856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 1117005968225271886) (lf 9002983994349209714758) (lf 14161436819)) (node (lf 1564847) (lf 9150404814656219037748) (lf 1564847) (lf 1564847)) (node (lf 8389369947) (lf 134153237331980) (lf 8389369947) (lf 8389369947)) (node (lf 16980599005) (lf 909808493555515404) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832378013) (lf 7896107262643771342864) (lf 14832378013) (lf 14832378013)) (node (lf 99135754527527676485877768) (lf 9150666024534118629430) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 1004410480989077554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 1044956066809085964) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981531652258) (lf 7896071240443822080028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465225) (lf 9150593976835685220424) (lf 5436465225) (lf 5436465225)) (node (lf 8389533805) (lf 120952655151184) (lf 8389533805) (lf 8389533805)) (node (lf 3162439) (lf 1044926379994693668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109960827576454) (lf 3506559) (lf 8560199075189475590194) (lf 109960827576454)) (node (lf 991287) (lf 1135017065582231592) (lf 991287) (lf 991287)) (node (lf 8120901719) (lf 1004413776705437704) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 7231925392399170682888) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703364) (lf 702640712344371216) (lf 1098993765584617552) (lf 98966516703364)) (node (lf 97926681115941660810297348) (lf 900818887158333492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553499295962) (lf 1004421474092253204) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105591) (lf 127550328438796) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1080943082922999824) (lf 1319055) (lf 1319055)) (node (lf 1044953874296258696) (lf 9298059838636526469184) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449944167) (lf 107764957970500) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 7231871355800711905300) (lf 3440925) (lf 3440925))) (node (node (lf 1433647) (lf 963856087936303132) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9150566958536455831630) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 122609640243282) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 1044942872669356068) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 1044943972181000228) (lf 155655)) (node (lf 16040452263) (lf 1134992876326518812) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 9150666037728258162766) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 118760074477656) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 107212048072720) (lf 97863783284786) (lf 5033517067)) (node (lf 991285) (lf 1117005965339246632) (lf 991285) (lf 991285)) (node (lf 5973385289) (lf 1004418174752014344) (lf 5973385289) (lf 5973385289)) (node (lf 8121147497) (lf 8117369107938839773192) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159251) (lf 837748699420753936) (lf 1044956066809086032) (lf 12282159251)) (node (lf 1026930679425286276) (lf 9298059832039456702516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138553499295900) (lf 122605479493652) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056431) (lf 891803990382395404) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 8855401004873196158992) (lf 1564827) (lf 1564827)) (node (lf 6107521035) (lf 9150512907644345892928) (lf 6107521035) (lf 6107521035)) (node (lf 6912794663) (lf 1004418178778546244) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 972858889278406676) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1098997064119549988) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 981880382318559272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 8265123247394833252438) (lf 64327403610195) (lf 64327403610195)) (node (lf 7718199347) (lf 747672307484426248) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 123156241842216) (lf 1044942872669454404) (lf 13892706443)) (node (lf 12953542813) (lf 1135030259721961512) (lf 12953542813) (lf 12953542813)) (node (lf 136354476007624) (lf 105014500835340) (lf 136354476007624) (lf 136354476007624)) (node (lf 1121531563521933528) (lf 9002902895471056437256) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6107144219) (lf 6715425569931664982032) (lf 1098997064119713880) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 8855446060660679245876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106390194929471083827036192) (lf 122610042732580) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969217) (lf 1098986069003108364) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 85767544438812) (lf 4362346513) (lf 4362346513)) (node (lf 5033730061) (lf 9150593972437638709312) (lf 5033730061) (lf 5033730061)) (node (lf 108807751488355205487820840) (lf 122608834707526) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 8560199058696801173524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 8560181054193896308774) (lf 2617319431)) (node (lf 3557072917) (lf 927841584031383592) (lf 3557072917) (lf 3557072917)) (node (lf 64327672045589) (lf 9298240000213807661152) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 7748299118475156291592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 100066497560630) (lf 1098986069003436100) (lf 5570207763)) (node (lf 16980025501) (lf 8855446057362144362542) (lf 16980025501) (lf 16980025501)) (node (lf 9224371956933029675162) (lf 118760074313740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8560262102494514708488) (lf 2072701) (lf 2072701))) (node (node (lf 10477894764999764770828) (lf 7379562399781945344016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933703852101) (lf 8043681236124437119030) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 105014501408806) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 7248412684) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927599102173218) (lf 7379508363183486566428) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100949364644900102929465358) (lf 1117002666804412488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621465800) (lf 1044946171204460618) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375425) (lf 9002983966861419020308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 115455969345578) (lf 2751602697)) (node (lf 1107989974220161174) (lf 981890277923356712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 122604673597448) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117027414004498612) (lf 7231871349203642138632) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5704491029) (lf 1008923977362178134) (lf 945866977925791818) (lf 5704491029)) (node (lf 17248559265) (lf 9150422829054728552500) (lf 17248559265) (lf 17248559265)) (node (lf 8389402717) (lf 1004400583371014164) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 1044916484389896204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778273) (lf 9298059812248247402512) (lf 778273) (lf 778273)) (node (lf 128107668906183) (lf 9150449853951027707962) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 1044940128856637490) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 747678904554389524) (lf 3490065) (lf 3490065))) (node (node (lf 22542605918217) (lf 9298023790048298139676) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434569) (lf 963883575726997582) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 7248535632) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 909824986230177828) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 115454224498724) (lf 77978150488493595035746308)) (node (lf 1581231) (lf 9150548916650155622428) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 1008923970718318676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242064) (lf 120959097733212) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140957195) (lf 89620666974236) (lf 1098976173398786098) (lf 1140957195)) (node (lf 991273) (lf 123151745450024) (lf 991273) (lf 991273)) (node (lf 8120967257) (lf 1004423672310235144) (lf 8120967257) (lf 8120967257)) (node (lf 8121032793) (lf 882780299124572168) (lf 8121032793) (lf 8121032793))) (node (node (lf 14429905047) (lf 79170474672144) (lf 1099005860212703312) (lf 14429905047)) (node (lf 56630687883271) (lf 981883680853753908) (lf 56630687883271) (lf 56630687883271)) (node (lf 778327) (lf 105015306240036) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 97861903990796) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 8855419019271705673744) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 1008911876090396736) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257831) (lf 1044942878508122180) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 127550597431332) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 819754091852234792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 8855446079352376918102) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 74772159496200) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 810743601377476654) (lf 8117513256112264724548) (lf 1187857)) (node (lf 16980074677) (lf 7084360467899201519662) (lf 16980074677) (lf 16980074677)) (node (lf 104576584825608357357895706) (lf 107758515421196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 945830694042075144) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 7600869285471334072336) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714764448) (lf 7248535588) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050849) (lf 1044943972181000204) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813469) (lf 1080949679992406044) (lf 15100813469) (lf 15100813469)) (node (lf 6241787973) (lf 9298276011418640646208) (lf 6241787973) (lf 6241787973)) (node (lf 108807751488355205353373736) (lf 1044943978019749958) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522863) (lf 990873288056635412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79187223900077411688054791) (lf 3457393) (lf 91266713518118) (lf 79187223900077411688054791)) (node (lf 12148170901) (lf 1080963973643681832) (lf 12148170901) (lf 12148170901)) (node (lf 1761367) (lf 105015306608690) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9002677715489687502856) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 1116998271643877440) (lf 990900775847329862) (lf 10403094675)) (node (lf 532543) (lf 9298239972726016966702) (lf 532543) (lf 532543)) (node (lf 53332555817045) (lf 122610311200780) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 9003001974662858768392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164980977407000588) (lf 8043645186436697161744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933166948361) (lf 8265069186607118663734) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 107758515421226) (lf 1925351) (lf 1925351)) (node (lf 3408135) (lf 1044950569250865164) (lf 3408135) (lf 3408135))) (node (node (lf 1368103) (lf 9150395794262824747036) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 9150548940839411433544) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742763) (lf 122609103372362) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 9003056024455457079316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 9002893911361545863218) (lf 79791760605864921497911300)) (node (lf 3691421737) (lf 1135012667535654952) (lf 3691421737) (lf 3691421737)) (node (lf 9076798002144061472918) (lf 882810539452432392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 747672312182259720) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 1080987066810892384) (lf 945866979670638666) (lf 99516339626131)) (node (lf 680003) (lf 7896071253637961613364) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 1004411578487455764) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 97859890610188) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 8265069165716397735952) (lf 778267) (lf 778267)) (node (lf 119310502109321) (lf 9150666026733141884986) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 945837291111481364) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241161) (lf 8855337961075482624028) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 1135020364117213262) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 972892974609006674) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 1044932977064558628) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 7248412708) (lf 1335429)) (node (lf 1581201) (lf 9298167905236374257692) (lf 1581201) (lf 1581201)) (node (lf 120410953375891) (lf 1008926169741606996) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952553) (lf 127556167499880) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973575) (lf 95668450738216) (lf 8560181070686570725444) (lf 1140973575)) (node (lf 67623924949035) (lf 1008923970718318632) (lf 67623924949035) (lf 67623924949035)) (node (lf 136904298930391) (lf 122604674187272) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 8560172030501967134728) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270357) (lf 1134986279256391696) (lf 990907373990936658) (lf 270357)) (node (lf 98531217821732469624815622) (lf 1135006070466052148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827031) (lf 122608700391460) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 891820483057057804) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 9150593946049359642640) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 8043744292016778559552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 107759388057668) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 7969876226739257507860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 801732000385220646) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 98961684070440) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 9298239994716249522262) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 1044909887320064008) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728588) (lf 95668451049518) (lf 8560262135479863541828) (lf 10035389081661512728588)) (node (lf 1581237) (lf 9150395804158429397038) (lf 1581237) (lf 1581237)) (node (lf 138003542139083) (lf 111057050353676) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 74774039101448) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 8264952072126085890064) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 864791189650931766) (lf 57729259987013) (lf 57729259987013)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 945866977925742604) (lf 17249018049) (lf 17249018049))) (node (node (lf 1335331) (lf 6862972507520915324956) (lf 1335331) (lf 1335331)) (node (lf 6241787917) (lf 8265069196502723313736) (lf 6241787917) (lf 6241787917)) (node (lf 136905372803301) (lf 122608834936902) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 7969939277134040809492) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 9003056034351061729318) (lf 13355786375)) (node (lf 134152566751380) (lf 900822184887795752) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748167) (lf 120959097626716) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320629) (lf 891787497707962376) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 981897979403911246) (lf 8560235114981610897478) (lf 14161207443)) (node (lf 1581247) (lf 819754093865517108) (lf 1581247) (lf 1581247)) (node (lf 6241869909) (lf 12818677772) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025498824900700) (lf 81366276538380) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14832345243) (lf 9298023783451228373008) (lf 14832345243) (lf 14832345243)) (node (lf 57729796874249) (lf 8265105215404137693238) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 14966161450) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 1044953867785797644) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 7379562406379015110684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 9150566955237920948296) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 137454927306954) (lf 118760074313808) (lf 137454927306954) (lf 137454927306954)) (node (lf 3260741) (lf 91264834125860) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 8560181060790966075442) (lf 900799099506311300)) (node (lf 532535) (lf 1008916274136809512) (lf 532535) (lf 532535)) (node (lf 5973401685) (lf 891787499385962504) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 945830694041763848) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966516703378) (lf 6641530507245635469328) (lf 990907372917112912) (lf 98966516703378)) (node (lf 1728707) (lf 9150449850652492824628) (lf 1728707) (lf 1728707)) (node (lf 123709890977949) (lf 81370236452884) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 115454224138252) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 963849490866536464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638241477) (lf 909834883244310596) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 81371108507668) (lf 3473689) (lf 3473689))) (node (node (lf 7046766601) (lf 7896134290838605381660) (lf 7046766601) (lf 7046766601)) (node (lf 7584096337) (lf 9150548944137946316878) (lf 7584096337) (lf 7584096337)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 107757508788260) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 115455969345572) (lf 1204363)) (node (lf 131954281660560) (lf 864786790262095912) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 1080987063388209236) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255348851) (lf 134148204101727) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301985295) (lf 105557411561507) (lf 909834884116725828) (lf 5301985295)) (node (lf 16845856947) (lf 1117012562409111592) (lf 16845856947) (lf 16845856947)) (node (lf 123159866687688) (lf 122605478772748) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303956185305) (lf 7748524298456525225992) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270345) (lf 8264925050528321617936) (lf 8560280160873489334360) (lf 270345)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537232) (lf 6375997476) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034801) (lf 972885277557686284) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830173) (lf 783712100156768284) (lf 6509830173) (lf 6509830173)) (node (lf 6241787979) (lf 9298122889031309770816) (lf 6241787979) (lf 6241787979)) (node (lf 66528037642281) (lf 909835982755938374) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 9002893894868871446548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 7852171315) (lf 1135006070465789992) (lf 7852171315) (lf 7852171315)) (node (lf 48933972254741) (lf 9298167939321234718810) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 6124985639985762959368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805715081) (lf 864790088797028387) (lf 990899677409542212) (lf 10805715081)) (node (lf 2072769) (lf 9150449847353957941294) (lf 2072769) (lf 2072769)) (node (lf 120410684874907) (lf 14965932044) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 8560235080896750436360) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 7084369458605781860368) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 9150449851752004452406) (lf 44535120453641) (lf 44535120453641)) (node (lf 942147) (lf 122606687223846) (lf 942147) (lf 942147)) (node (lf 9482761497348356702400) (lf 115454224498700) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 417827) (lf 9150368772665060474908) (lf 417827) (lf 417827)) (node (lf 7315431437) (lf 963880277192114248) (lf 7315431437) (lf 7315431437)) (node (lf 9150666052579048063176) (lf 1004418179181199434) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 9002956945263654748180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 108857020432426) (lf 13355901063)) (node (lf 100617327796375) (lf 900825483422728232) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 122604673400840) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 990866690986508296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 1135020366734786638) (lf 990900776921169990) (lf 1220629)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 134148203995148) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 81369229328396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345237) (lf 8043681215233716191248) (lf 14832345237) (lf 14832345237)) (node (lf 99135754527527676485861384) (lf 7379562422871689527354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 891817741525762098) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 120953527566348) (lf 3375377) (lf 3375377))) (node (node (lf 1035923583015338118) (lf 8043645193033766928412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223439) (lf 9298167929425630068808) (lf 6510223439) (lf 6510223439)) (node (lf 13429788193594314408036) (lf 122610311200848) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 91266713174052) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109960827576452) (lf 3539327) (lf 945853783786258482) (lf 109960827576452)) (node (lf 4362510377) (lf 113255335444520) (lf 4362510377) (lf 4362510377)) (node (lf 53332287332425) (lf 74773166686216) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 7305712368694143107080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 7895909104260166680592) (lf 990910671452045392) (lf 1237015)) (node (lf 125907571875973) (lf 8043681235024925491252) (lf 125907571875973) (lf 125907571875973)) (node (lf 123160135155868) (lf 990873288258060308) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105583) (lf 7248052236) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1116971880478834704) (lf 1564833) (lf 1564833)) (node (lf 1044953874296242312) (lf 927847081992372288) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986815079) (lf 107758515519556) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 747678907372978196) (lf 3473693) (lf 3473693))) (node (node (lf 25841409253391) (lf 981870486714220572) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 9298140911126400680014) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 107759387836452) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p31976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1062151c2d9054507860e081e083bb07040ee41e38382078a117c1c3045d08ce0e1823288430bdc210441b85ee106a0edc1c103b50cb6179832c88e3145c238446f8a2e11ba236c51708d9098e16d826284cf0b6c1334237838608da118c1c3046108d60e18234865f0bcc197432b85e60caa193c2f3064d0ca61798328872f0bd41cb439985ea0e6220fc2f7083d11a628b846888d7145c23545318a2614c2265c5150995131e28a84c6898b145426244c98a2a132289dc2f5227514be289852e8a5b144c29645338a2614ca908c2f3242147de17b91f6a2eb145c8ba518f8386463a8bfc2db22fd48b6020915481e700f48fe80f2a457057c03f5229904e1dd643287748f0f1e1c0bb46638aa2198a7c2c64f10bb0bf43ec885c9f033e047c25227843a24ea912c5970b1e1a8a1bdc05500c20dea105c71504160652908c0610b320cba17ec2e905f942b6394848309ca039c90891af24453ede7db8427088210f47ca4fb79f6e10d42188f969f6f3edc22490aca07b40f41448277148940f659a827b14bd107617b841c9efb110421e8f7c9f0348947c084492079489621a84311ef9488e0ce9221824a052a90fc435215d487609c80a10329486e390848109ca48440cf882f02961e0e3e88782a40706ac901521982561acc20484ac8a4f142c2934307807e0c1a90bc5170a26127290ac58f0b89484e2f885ef0ab94846285819f09ca148a907c28f051a09f4521520d8b1e1702905c055241300f403a52079f3e42ec21490b2a2333f2c86084332231481637e87050dcd107631c841ca0a7145c33e831f08dd3e167c290530866410a6ffcd091bfe10cc6ce441d81ba1072901c50b0e52148c8cb82ce967f2cfc144827714a12cfe536827b167d4806069841ea3ff00f407a91fd803601d28fdc5170a2612828fcc05503c147de28a8517083147d62cb85930e29089e0df82269d7b0bdc069841c9d773aec75e84291d893aee21d842f1d7546463969190a3e70bdc20e51f190821d564108754a3df00f403d51638382163c0ee47a7a2c61e9a2c2c099040509762c2862504ba150c0eb874d107147b62b285aa8bfb17f42fc855ca3d706f404181fa8a6b1ce429a51e989222f328f3c47d08f211ec5ee51e58242046477151e3a27e478c569828d15b9478e13b827d15ed478638286fb0d51477e38c86d2a3bb0b64315862f05451f6641087d88edf20843b751db8c2e185438a51d9851e193a8ebc6e50cc91dc63e287709d9f3af476784311d2947561dd83bd1c710b862cc82e0a3a703ac0a543d78a2602941eb51d18e7a14ca8e7c7190d5e177426e86d50c1e21b4437884aa39b142c39284030a49472e2b685cf037a020c0e681f90f4a1e3a8e4d1a90e561c528e2c73d2389471e04381f88f63219c3d851c58a2606cc29a51c3814a03028e0c1f103d63f528dfd1bf0ae215b486351bf9ffe15a480051bda37a42a42b79110a37b15a42b590aaa377037421051b985e6016c055832ea36f428c1df8f40a36b21e43d351b382fe064406051b18a1614940a491af904a1dee437877aa35b18448d5d1630fdd46a635b86b50ab9469e2e9860083bf07040ef42e183820b8284dd0ed2152468c84d50eda1da0e9c1d28f46a1db43b41df8f34a34b05ac05b51a3875a0e9478d51a18bd218428b5c519015645aa8cfce8f233b3adc1df8e2ea337466c85483bd1e8d466e1dd83c11e3546667a19109077e42928cbc7cd105720b441551958d6604ac14c519385b21b0c8c8c5ef0e290c160208304a31f18e406e8232a31b18a42ae86730ccd462e2b381caa313161c0268316a30f079c8c2c1c90ea701bc3c888690ea5460e09f918189521f4e36385048d5706e43c787d31076072c17e86450b551a9e35586fd0d4d45ee0fa81c88a97152c2a4917a8d9b1b342238650838f06e40e341cd837200cc0e6484590c221128bfc681021e099a8bec1b9039945ee258841ea2f310d406380eca2ef15c412681cca2eb1a04087846ca2e7067c0bb85230f0a21e4411517181da1e543b6c8470ed945be34986990e2903f61b9807c81ef1ae4263407f81fa005407b407d80fe004403e516d8a2614d28b3c6970d3e1c52002c2f106da0c1a001c0050006459a8afc0cf019a06523cdc5ab22be1e6a8b5c5ff07ad45a628c85ff07b50c0e1788302a27b070c129913ca2cf188c11347a38a320f5a3a6c74d0f451f9641087e4a2cb1be4308887722c721e442447dd85e20c223a1c7430fb9458606880f8a2bf219c41d515585e245523d2c8670f491ff600f80fa8e8f1d1c3fe515d8b020c5241ec5ab0e8b1d1441e515b8b5614f432447b58e8e1ed23efc7450fbd456617883068f3b1e7443487b2a2af21a43ce51558af20c228a9c02d00523bd28a8c0d101f5453e77885771df94536433879aa297160c2d55149834a142c1fc80670a4a451e05d914590521d964288764a28704240868024a283042c08380248cd71ae409884c685c301840f042cf859e0b82332c66b0a92199289fc287050209c459f513d81a218bc119513b825e04c41cc41c98372072289ccbdb07f2258a89bc3f107ea0f744b7513587e60fdc1f08bb6a267016402e8194a263109421b8fb8a25f44bc8988029005a3b5a898d12f1c7a00cc711512f805600c401b8e249eab3d547ac83bd22413d561df83bb1ea9) (ReplayFast.packedGroup 6 0x6cc29984cd238a11cc51e8495162a2c7c0cc810301ce087449d809300ce054442ad24d02451cfe2f383c68e6316641964613830a030223fc6af095d0a6e14d8b2d08fe2ca41fb86130e62492a375c1f51d6d184e172873e88ff0a6c39e91c6858304ec36284c88553039c0a542a786320f64385846e85372b741548b05054e0a6c4e782c115ee11fc27d8b28853728f45968b050b420fcc15f8af7033a1c9c37787cd0f8e1f2c3b387bf109e18348d08611156e1bc41598ae7024a0a6c8e58211127601ac05d460d8c261bac30642a7947a2cb41548b050b420fcc59887190bba184c429884b10aa20ac42387cf164a273c8cd8b2909ce149436a81ab0d622bdc1538ae6a3370aa45828a3d165a0fcc2d08b310bba1c64309884b108e21543e78b25139e06bc38c82b115ce1ac48cd86d4964b2cb459885dd0e3213cc36a86b115ce1bbc1528af68ddf067493842a9965a0aa459483f70dde2cc459289cf0582492e57b81ab24952c960cf84e9249d1bbe1fb87250bba139c37781a50a491bbe4128829108e213c93542a9965a28f459282a909f6273a154c6ef1276066c04983fb24d21d843b2877b0f9649c457b82a903662b9c8cd9258a4e31c9c167526980ce02ea377c1b123361bba592cb2d147a2cc438c85dd24d206bc8b6919b162a12541448b1f15ee0a9c57386b10daa21cc3e28865164a49be27b8532a4d32cb459885dd0e3228f44e784f3033249a449d809307f6019c05d926d8ec21d9c423885324d71b54378860ea4d328f410b918aa4cf1d9c3e6524ba4c6138458a447f83561ca416787cd10560fc423f852689f713ec92552658e520b3a927d24f24c71ca416791970a49498604d83c6a4bf1d9405c525d8aea171292dc84f0c214966092814ca4a3494451e5257829a46bc29252558f9e2152929c1b10a652b7651e8add24a30a24927c2bf15ed49363bd87728ddf06640d8916d0a6611cc24a84f5162a2c7c59280e70206049c204814b0efa1de4405881908a61bbc256524b835e14ca23fc47f16292b7651e918b057a2b72924c5e70c21491e29292459056214a56ecadd238d490e3f7875ea3170a2457b4add95ba0cc48c59241842e01f291fc5ed040548ee0cd923aa47b02e48ae8610a477024c0a680bb24731d943bf52378d5e12b291ac6d5243b211c4125219a39a481e8a280b8a3a306bc8b64add95ba471e57b8289147946c62418b1495bb0af456e51a380a2014c0ca519b899a14ca8ccc7490f11451e20191472399464605b860f22bb1da442a4add960a462c1718adc9ee717cc1ec4add939e2cc456e84cd09d614cc5944adda2ba0dcc1b78063147a273c16b866500fe47ec58a80e71ef23dcc7b58f6d1eea09ec21881ed15ba3dbc7b3805523221284280810f0d0212d425991f50416077a8c8c4730332125458f810302461dcc3bd83b302a145764e7807f162a039c7b8848322b9462e4e78a3d00fe2c540738e3d00ce085c49d4f858ade3e128c3c4e3162945de2f98618a2e70c64237515da2da2ca28adc09b01712cfe427860e90ff037431c823490fb004400d80fa8d5715bc355420b85ba082a43dc50b22e521e62b1915a84bb06ec12e4877833e46c2437c02d230d21b67db92068d9b15a43664869a3364662433c5152439219628692188d6f1adc8c8430985ea0c222c2c2d50b0921869078b3e90b7144c8e848518ba2471a416c2eb22b9208601b9176903b06e48c547d18742468a0e2c1b9038907ee0de81fa83f306f40fc438b85da0e2a292c50b0a490c461758310862f0bac18b41d78376075a0eac1bb03a9080e16a8202839706e40e54225837e0892207c2ef081d0c4e1758312862b0bac18a440d85de1032209c2ef082512be28684ae878f14441e3474f8fa21d3a3e7c7d10f9d1ebe3e887ae8ed31f443b44177905a05da3c0c82d0f011fce41687f28f8b20b440e4767905a1d9a007c7c5001d1e663e287988eaf1f143ab47b98f8a1ee23a4c8210e91205641088148fef20843fb475d90421d723ffc8210ffd213e428884e8fe321443f847eb90a21faa3d5c8510f55201643288049017219440547e990ca1fa2423c86f10d9206e437881a900721bc40147c190de1f02419c87910651d2e43c874a903321e440c480790f2201a3f7c8790fdd1efe43c87be9073211c42d4813908e204a3dec8470f791fb643087ec8eb721843ad481190d220423ddc8690f751e36433878c8e83219c3a047f990ce1fe237cc87f0df120de43e86f8906b21ec37c483390ee1be22a1c8350a8520c641985428f1b20c42a1478b9072150a3c4c8370a8505de3c581768f0b1e240bb474f8f1a05da3a5c78502ed013e3a7804e801f1d2c00747498e92003a3a0c741001d48ce02087dc85330b4414c429b85a20a6a256c50d0959114e287845288ab143c22a43c98a220f22208c2ef0821148e28585228a3f142c28f45218a161482898c43f22610c1e178830681ef145407b45358a2614d28fcc1c123f1480617b9200a39b06a48e651bb8c7246ea918c56d039946561689194a3130bac8c4430585e20c12917c577000919ae27c866a841b0b7410643db8a320f6a261c51509850c06178830087370bd41cd439585ea0e521c9c2f507250f5628c83d487a714641e943d98a320f62132c2db04c909a616d826884d70b6c135441985ee)) (q (ReplayFast.packedGroup 6 0x6fc41887df26c60b6c16e81db03ba4c4402280190a9e31d463d8397066e0f0c4165387a6c60b6c16e857b0b02078c02a8c749b674c446354d7d9afa07d49c34d7da6c635f46b88da39b664d8c1d88da29afb35f49c3cd131a5a0efc6504d7d8b020d14024802d270e07243c787970f221d0c3aa8745105a01bc2d483ef1af9469601691a4a70f00b49c3938987620efc1d281c9248716041a280490f1e1e5c3c887430eaa1d14416806f0b52068404d860524854e1e016834500924e143a1882d03921e5c3aa806f07c637929c2c02d0b020d143c7883b103a0a1c2d55365994e0b6c16e93650a8a07729c1c02d04862072956d2ad0b554e0693185a8a6ff173c3c6537d802245629bdc2db05ae21829bcc0150fb94dde2a78396a6eb00443ee5365a6ca329a9b9c7470fc54dc62b3926710394dbe2b8824303954db623e848f13094dae4c48479132d4da6288809f02ed4d9e3ff8796a6cb0b6c16e87dd0022076a96ac7490f2d44de96a9137176e0f8c4b0536385b60b749b0c59900c2078a9afc2db05ba458a9aec2db05ba0e4c1ca854f0032078a9adc365060d4d6656e928902954d5e2bb9232a6ab16041885353816201ba9a8c05706594d3e1b685c6a69b15e49a5c03f0fb94d2625884fca68f1a24220864ea68b1e5441c864aa68718b4330534186da0c0299fc36d267b15dc180533b85b20b6c99cc0dd0c7208da917c041245d4cde42285dea66b12c42825333975609f459e53318f5e1be28ecc623018a09ec11387b110ae4762997c62f04614cb62e791ea8eb71d6c3c9532b868a16040248316a65315e418351ed866e16048f6532788ae3af2992c45706ce163419653238c4e032c207532181a603e298fc579263b0dbc183531b95aa09dc5744d478c9e34f641c8794994f329c6a383b91a794c561b89314a633188c327485f8c9e217c98bc79922f94a16057928484eb28dc13a8aeca62b15dc183531384f609dc519531185b60b7402a81daa61f17a430752f388fa4bca58fc2d10d6220ca4b1c727034e2c7a4acc96312b22edc1f7896092b3100c1f5895892c7258c5dc83ed17b546968d281c8a4d318dc934530d8d621b52985c09303360532984c5e908021842983c183099549ce04f9272a60b1e8c1ec8b05871a2c12981c7350d494c0605080a300494bfe09282998d620a6242dc1b310b54bf638d84d30a494bee0d78530a5f306c48b652f78e524bd60d483ff0a4d4bce081866f08a521d62798874a5e313ac54a52ef8ae60bf290ed21d0dad08ae8a080250456099a976c68f0d1a44b28f4c47d0912303a8f3d1e723d230c2974c48d25d149262cf9248a5d7043c23852e988f2123c5e740d781b6035c0ca4f559eaa42d2973c48d09062f1a972c4e709d2138450352e3a5c6265c1ef8972a5c70fe41f18c02a5c34b849718be107de2eea971c3e90802301a970c99b12e60f9c4b252df89c6120c90152dd8bfe02ac1ec52db82b2457a96cc04101f14b5e3e087c8a4cb06ac932412b8d6604aa96ac3df07f20fc44ac52d3a5a6265c1fb899aa5a70fe41fd8c44a5a318bc3335281824e136c8e94b3f89e6177438c819f07ee493459f8ab68b93066c38c80932501171e2e385450b9128f60cd87670f0228f2967c09303360fe49269145a28a02da93cd279016d4b3602381d6a597067c1fb924ca5931abc36a52b3a566052a963c7050cf61a0475e84c6a57f138c95f52c5820e098a95ec4e3034a4af2961c0d1045d4b06087846ea57f477c90e91cca57b120c291921d0da52ade38d8ab6a5770bdc17a84c4a5731d3c3fa52b7826a065295ac78302994ace3c087c290eb0494358887502992cfe41486f1167d4ac63c186d2a55f0b443df874b053203fc1108266a55b1d1441852ab8e8a1f52954c1af24954a9e01e80f8a54b17cc18c83d8a54700f48d18024a543468c03a529f807e0c0a94ed15f01f14a6e2a385550ccd490e92183c6a5330c641ba52979d6a39640f48e68a52b15d4333414981ce0522949c1f120254a4640d8824a51f0684946c06701714a2e167814d25131e043e65287813602da942c603043d4a0e8d282fca50317748c844fb8e5e13ea93fc38122d504b6096812f004949f63168ebca4f7065412f820ca4f31d943c252778af2199a93ac6790e2949ce2f683c6a4d318cc38a52678b56498e3a28790a4c3188c3c6525180ae01da8c8c0990bd24642921d243016d493e385820ca49b13ac38d8524a34320a44278765104646d404c85e9234216140f780b8a4971ce429952398af2456291ac71d059e1b5442387c8a44f01a405c51c78356498a3b1c7750ec546c60b58b1ea34b1e643ed519ba28a149a8c5d14104d1461e04f83c896630494275819f104a1dec049814c965b100c9314b298bce4982592c09b07920d143084b1f859e499c05b4af790321de243ac6d50f071e0c43a421da4a2087214dc14d247202da10ecb31043a2ca48c3829b15ee087459491b1240504ae09584ae962b163c5734b0586361572573c05503bd2ade91a85248537086414d4a3da34a053210eca3d043a462a4e7c5f50c3124ee2c781de843b0af44e7829b0e7206cc29984cd156e28f410e893b0126066c9348b150ec2039c3bd8150843b087414d4add8e3a0b3a55bca3d23160a6c56e82bd156d2b7658283f5244d2ade4e7829b0e72) (ReplayFast.packedGroup 6 0x10b4771878f0f2e1e4477287430eaa1d141c38edb0b02363c3c685cd24850e1e0fa8c9f19360cac196845f27223b741cc84b9079a065476f852b06ae18242d78683094d003e2a38545004e004c008800f105a453c1c38ee91dae3bac310937d0f1e1d0c3fc938f1dba4e461d08edea71f0e641cb84a9078610349c2844f065a3b6a9bec1f50abe07221c3c5470abe151417783871fa23ddc31081b903ea4df47d1938f0f1e07229c7c5810e861e349c2838507860e5c7d4537d83ea1884196844f03924e343c78fa90ff24df41cc538d87463eca1c3c5470abe15141dc8f6d07723ed41c383ad27170ee47d243878c4207d40e4878f0ff21d0c1dc8399072e12a41e18411081a001c227832d070e3e829c4c2431f11176e2ed85a8a6fb12a4206514f8abe393471e8e4f1c46188412488d1a4621e5441c914e905b151c2af8545004e004c008882d023223447128e2d9cc60ee472c48d18c42031c17781b9049a234471c9387081e104422784a9065a0e647158e2d0b02173425585431c6a20e43b6865122f23ab6363813f0a0923460dc88d126fa1884063841109520e6475683a31d6d4df61268621018e4df4918878f0f2e1e543fc876f107210448bc8651268e1b34254813f0d8e3b162828ec4a70b16041a280490629453e345864ea1e7160c966482d905a43cc71d511f8b020d142d550f39e0207d453983571e9120b641681191da920b608c83db87723ae21c3c345105901962ee8bc4801f151c2a2801300224d741ed800f225a3d8c1dc910e801f031c2af80270c42003c8919023037209349c3882108221e5c3ca84a90ede20e48bc86510d9a04fc3638505223d003e2a3855f0a8a009c009801100ca40bc7688f610372234431080c7004e004c008840f0822113c254832d073243848798049010a003a032c621018e151c2af8545270a453c71b824d00ca003c9c3841109520e641c38f3aa70f06e44684065818e0124797832d089e103c400879900ca072a007c24d0372188406382ef0e82003c42b880126cd4e169be83b920294df631080c703720934410878f0f2a1fe441c9367881e193c9b2c44f26c71a0c251535d9f9a3b9c1dc8fb087b70f6c196844f018e046c9ae43db87b6046c75143db818e11441ed834326bb3b4c730862103723e9e20788d1a6ce20821edc45108e6101c4688bbf02363b447698e611c6e0eb41ed879710410f6e228846908d61c2c0c583db072e3e9c08d8eaa87b71ffc3f283c307b60c4c1888399000e14f42548412a5d71a04975533b80320e5a989c327065e015c1bf5311806600b471452d184a64b42942c57300760722907d1570f2147b62589200a36715cc01d917ca34b15c431181cb044e38763d8878e9c2f06749454e0f8196189c2084de189620e526e5c5470aaa1982660c457065932866608ca099770ec465d41d5a29a0752660ccc10ae615b46ca4cdd8aa215242e24cd1866201f2660cde1193632b46e586ab0076079412381cb0f2a20e499d82db05ae33446608433023a331c7078cdd0c42483c3274e0f85b60b5c34e88609bc30b6416d8de09b970b6416d8dcb1bc3093c9614dcb993632b46e5803b0d5607a440e87970fb24cec660843305fa0d2465d4dcb85b20b6c11c824d046218bc66e4db385ba0b5c10f4da38f1e1e5c3c887430eaa1d146c7c3570b0201242d4806f07de0c526bec5810c120cf42d44d718b0216a26b4c2dd05ae46cc30c821e9acf07742a2937d03b5357e16e82d72366087a653c62d23e51aae653935f0d5534b634e85be9a57020c6a6480d8492072a355d3650d5620342b385651a2520366c785731a551aae9b286ab194d1fc63f8880c9a37210c687c799038d34360658740991b12c420c4c83a62628ba635c03b18d6072a63dc68b043931be34191e298db004400d80f88d5731ec35582391b6631bc6368d2b0486359a636c2391b6631b411f8d0e98db08e46d9936305b60b741218c6d1abd31be68982431ab11aae9b182dd05ae1aac6b88d8f1a2616049888c6f00920d140fa802d03961e5c3c887550e8a01bc94285a898eb1a2c0e38789a4c6169a355cc7b26c635a46d18d7d0d5634b43c48c8298d71e443a291ec8f1300ec19b85810c4606fc174804903ea4e148d287430f1a0bf418a844308620f0c1c28e0f1bf2372c258935c8d5735f419b85810c4606fc17482db05ba1aac9888c650092076c0ee80190a9e34342e783a50f12346c3f28c8d072d1aae31186ab03ea4c4463a85cf18d535a66b48de11acd35a66f08d689beb4a0c0e54de185b20b6c16e8df503b51aae01d81b9066e160417481cb0d561e5c3c887d90e8a0bf48f685a90c7a34062ed878c98f74d8c16c82db05ba31ec6808d691bc237d600d82370aa207726f0c2db05ba076a6b4d36305b60b746ac8d5f1a1e31b66b481db0076015463681f5271136ce16c82db05ba08c411785510036078a6d7c2d905b6366c9978d589a030b6416d8d8f1b5e34ac70e8d6700764cec317823104a637d411c8d01086645f43cb87d905fa0ccc6f04c7b98f6363c6bece17077e3342649c0fb059219a2646c3c3062931ee6be8c7b262231ba63dcc7b19074c446494c7b98f6173c6d94c7b874a31ec63a8627190531ee9888c7a99070b6c16e81db03ba4c4400c854f19060e6425883bb191931d61d282e9270e))) (q (q (ReplayFast.packedGroup 6 0x106c8fb801f0aaa0e6c6b284471a6632646b78dd11bda159c0fa802d04820f146a481ca9acb34a470a8c8f1bbe37146b281f5078a4e0c6a4d3851a871f943cb4d3f8232323a69ec01f073532a62cd8df51952482a69cc02d22f532a669c8da7195234e41dc8db69a73146428b92111a7e386c69b83b11a91342e21a864e831f166c2c185811bea063c1238d0a99c707d40e54c699a7a072a0c7c5810b06166c6fa818f0b02160c08e8d42831f160c2c0818f23d604642cd9147193d063e0c793470b02466c6d4914719c634e463485370a26145c2cd8db91aea485c3cb87d926fa0bf290bcc690a6e342c0f981ca9b730dbc380870d263e1a8c90b4d398b02160c21984351aea4c7c6dc4c69806e342a0c7d14719c6160c28b8519031e48448cd811918d1063e2c18581228e338c0c7870d04ce34e4905c11923d534e62c185811a7215ec8fc51eb8a2e146463c921118d1451e2c185810b36037c6fac3ab195135b638085130a2e1c3435184a09953145c28c8ca89aaf00ec6fa4d0b8a2e146468547578eae1f9a6a9d22d193f0eac64f4d3b90761692683c427182533960d49146992f06f42b0937e8b970efc68b43ab875634ec2e547fd8bb216922e5c5cb1a611d66310864e8b970eac66a8ce51aa6341c3ac85cb26ba37f23acc5170a32160c2c093a28b97145428c81b90ace1d646ab85cb07251d6604180330ace145428c87590f1e07249cf917b03d208e464b8d49007a482c0578095027e1ff41ca4d5785de1e943c691eb0c4e18841498d6d273a3882437c04710dd354e1d58d3b87720efc9ca8d8099cb0eac6728d570a2a14641c9854724660efc6a84cef874237b21d5c3ab19de4ea41d693af275234749cd935d1b7e374431081b905de335469d856103e607246a9937f0f1d4ebe0198d1d075a4ea28bdc56722f54ea69d48dcea75b159c0e453ab8c4e096c11353a9874637a29d1cdb7242235229cdc15f0a261454280537d8662127a685c5830b02342c9088d1899e7144c28a939a99df33cc1d68d0699c7145c28c85830b02338c9088ceea573144c28b849e9b430f14058937c87574e8c1d583b71b7934ee28b85190b06160469d92111b414a2e95c83c6a337145c28c928a9b5b0fb404d81a9233602e26bac5170a32160c2c08d37242235d26a1c5170a32350c9088daca74f00f402a807a9b73145c28c8d4b242236e29d2c0d104694e8e6e283ad1c254e86922860ea73f159c0e6539d8c5e03441298234a72f4e5c609539b8dca13f29ccca6304ee292218ac04d0b0e0c529cbc47918414df628b85150a3225ac204896ca3d3123c8f44e1b8a2e146402b8365065112ae0c081890a2a037c0a28161095610bc4ff4dc9802a106a6c9c62f04691406372850099ab386c9be8d93272a37241d68cd4a72b145428c83950726004c2a387dca68f145c28a9346a7270b2403f476d81a21db29c8c62f0cd14e3e1348230a5170da4945538d833e4e2e9b68524a333031c3109198a6fb33541df8e1aa6db4914308525ba4b61f2a9aec5170a2a4d729b5c62d23ed4d76069841aa6a71a0c250534785ee46ea65ac24d039532a665a921119514a2e02b8328a36313cc1fd809303361c648d8928aa32b281c26989fe8e63018439851718e661aa27d3c34d0aca1ffe34781ed0b55184e0bc8612861f4db49b541d38ac64d1a082c7ff08fa103a027c78d010606f43d291eb03f20bbc3fc87410822103c082809d03a60c3c8ca87c1009d3b162c6832a8f6f45c4918476b8ff21daa1edc7ff0f6d0e1e01f804107b60e1a3e9c70b0c310e1e1c38e4c8edb0ac411a46cd8d12124a1edc009060200fc013876d06da0d8c1ed80c70c4210d471681b90d9a3b2475284511f4d1b362b8824d086a188406392310f1e1e5c3ca87f90ede20e4207841122f21b34328864f095204fc363847d1d891db601f802726a61db43e951838c9223462ee85a48fa700fc716476d886a1884063824d0ae21db476892310f1e1e5c3ca87f90ede20e420891790d9a1944254813f0fa63b2a3b6c571049a10d431080c711a21db476688210f1e1e5c3ca87f90ede20e4208917923061942410c1b910411db612681b9028a45e43b68795104123462b8824d086a18844685353807e0f6e1ed8ed4a48715846be82ffa4c60722004c03f0082009c009801105f215e417f8577001e002421a92431daa0f6c71d52438022004c0138119001300249ae4c9b894e33d4399871480130024726882d9c460e1e1dc8e448013151c2af8545070e20b464d8009229f0ee47da40098a8e157c2a2800907723db2004c0092715363e27e81310a0d0b9e09884ca801307d40e4878f0ff21d0c3108399072e12a41e193850012001c1dc8413089e0cb47d0400983ea07243c7874307864e1425487970eaa1fe431080090826113c1968fa106ae4d4a004c1f503921e3c3a183c3270a10b4213800907720b9c7d04cf5894e19d424f42e783ea07243cb875d0772145419683cd079633d47d78fad097212dc22f845d032a1c542958d8f015e0b9c8a7815d0a0d453e29584f90369363e04a813f0a0e1cac2534c9b9fa23ddc7d4862103ea45ec1cc83970f1e1e5c25483c30e861fe43aa93851f460cb42278fb308260d5c058800700dd20b61d6938c870f151c2af854505de3ba476b8eeb037207d4310842726fa) (ReplayFast.packedGroup 6 0x147a9d9cd651ee94ec627a84c8a75f0d441a28ff2a75316049b853a388f230428d2c049234a35c2988d3111d6d4e7e8af8110a7130f9c5c1483381b20652364c6c910653aae7688eab075a38da9c1c02d1a720d140248752a6ff043c134537d892e1aa29bcc03b039507560ea878ea6d700b40198e38a6d33adc886834521a54bd624692f4a66f4cdc3c95311a1520ce486952e782f611ba905c0d92415058e8918f57077e42da0a8c37300f5053e0a7816302a1486e075921a9b43493403085ff1b414b2e622847918693fd67fa910ca5830a1c5d552bd80ba078295bca6b04ee293a806cfff1dfe0e9c8065195a32a3ffc1d98efea4df2e941ef8b84827704ec151524d80c2077a4cacb8507ca2e924b8c97107be26528ecce5923b23fda90ecea71da60cdc74d521780be117c196520b853a08d28f8c013003201ea8f5d019047e3fa28ecc339200511561868454a377034411951a5a3e201ba43dc12510f5466e34591269feb1a2c8884ec586d6015c7624ef39de63fd41d68ef09de70efc1d28ef2a32b0ec41dc8ef0a2f7015c1954b2588022c923dbc0330f6d451e12591d8a1e7090c8d24c6b8aca31aa86bc71b257917261fd85c89a9303646a44d1d89123472662c1a91989338e2b38ce2a11b00cc0e44fa78b063e9a7e7c2d526d13afe24792e6965b06a45964ea383de43ca750c03b26213a7e0d7926e95bb067456e4e1b833e4932428c1bd10a119ae28a866a9c2b16042c190449c270cf41a48ff29c073f847b384491fa937fe04185cf03f137f625883989beb1a049604df18b12162c38a4ddf89ee4aa26d3c7250bba487496549599b4e25626e8c131098d37160d7852e9b87091c1258e649b7f36fc1ab833d1d3d36fe86b833f1d7d36e602f83289b6f36dc1a5833f212936de75083331d2536a60c1817b02c1369e6d38da907d210046004da99b4e25bc1f389949b4f0ffc1fe83e512e136862c8832a9aa7016c0ca4d5187e20fd41f989949a9736846a58d53068a35426a5cda11a963a3c19e8e969b43369c6a98da11aa1369e6a58e8c9b43354c1ab90909b17405419f90069aa335448534d538696354a6bec3370692400a6bccd79066e0ccc8874d79a1c60d2486a4d759cea38bc75b91cb1cb135be6b78241049a42226b7d3891f6935966b2908d049a3e2a6b2c24304823f3a6a9c351067243426a8c357067e425a6a5cd4b1d6a0cdc74e4d4b86920ccc7514d498312061c69fd269046934de28c80a5032934a6285850f1861348669080e701ca2bb2690c9c501d2276a68ec48308ee30c2592c5e701361f343e587670fe6213c59280b899df17dc2ae4ccf8e0e1e8a662c099080645148e64ca981360fbc2f383c8991f18bc3304c7d811612e41cc4c5f8dfe1c1c3734ad78e561a823edc515256d147626891cc8957067c0a5414d833e053224ec41b078b15249bc41818c46089a042c3c5010a332c6798e030782382a042c085028b33cc071cccf1c260ee46ef40859952166c042842308a2133428985170302062407189fd02c2037c1d58c0f0a3a32fa071c42308a2144c28b849d09aa303a042c4cd26d6144c0c081890b3633141d5814501be02140b080e31ba9127628b851508a2108c60643c5878a12ac6cc83c5095636041e284ab0b3612741d58cb0893b0f142558d170ace32a424e8d7d10861e6413ac03704e912ae25581190b36354a255d31f0b3612ac1d58c5e89574dac98f8c8718be33cc9ca8c8f095631f23b8ca7f151e0fac5484501a32a280224ec3c503e607dc68b931f18cd0f162cd8cef0a020f1465483370aca063c0428039018e0bf43ed87d50ee21e643a282750b56127456b4cef8756327c66d939b0776333a56bc28701d914060f983c519520cdc2b2859b194a0eac0188085018e0bf43ed8771093a0a14076449d8a26145409f8501194a051469443c5a6d633142cd83ab006232a419b8565010a0bf43ed8799078a07cc69243c58062349413ac2470395064e13a8ad681c71474500408581c6091c0c9936b01c6159c65485130a2e021421f84331be207cc9a98c6a87130f84541408583264dac07180370ace02146548d870852362c0f981cb0f221d141e2868307110f163c887450ace063c2d5833d1b010e260c785130a2e127419885a91b0218246cc419381c600dc2b381b9010a32a4175818f0a2e145428c81931a6e367412684351b0e0bdc8dd841b23ee3574061801f0aa2186c2aa839b1af20e2463991f904b2089c3da85430ba235420c9c0e30ace06e404280df19520bac0c785170a2a14642248dff1a960bdc8dd841b23ee35bc061801f0036154430d855504820e6c6e88193044e09640f043898ace06e4175804919c61e3c3a187410f1a0e249c241938f6a150c2e68e2081c702140718d17089234ca071c0e326d63492071c0850866345a042c0850a9247dc2bc9395032610d40714085810a4c749ca83c5088210a40c9936b01c50f166e18ddb0742382a0c9cdbf1baa0e846fe40e39ba233bc71040859952145c28a83c5010a4de420d4085810a321c21a8cf31931021606f912f272a064c0c08085194a347469280c11b423482042c049068a0bac0fa85670372063c08d80e901c6072c3c787910e821d142d5868323f6370c0428cca878b0f1469f842f0232321a1e2c2f10a2e145428c91bb26d6)) (q (ReplayFast.packedGroup 6 0x533e85194cd877a3d02a65c017003a01eaa64c335069a0d1c86854c7863237d2a62c86d1f6e10fc2128fbea7474e8c60f54c3971e276c26a8b8ca9833d141d390eaa97f0fcc1f883dd180152f62c883cb22f552ee02a9494a9731c1c38584710306131aa57c4df09d2305a25fc08b097e04f228fc3f70a3d3c7621a8f1ca91752bca458f78a95f10c42248f6ea8f715bc01c844910ba194a1c4d4af07ee0e22a3cd47b28f136fe6df90f921960d1475753a18362470a28fc7252742147a9d1c48327452cee13d8b3a967b09ec59e52478e4a491c30754b794be0a3453d54b587e62a8aa59c477152d52c668e8a93091e2a3a731d4b32962398aa59d4b103ca39baa58c1f103d63f7a73cd1cb1cf152be54283df15453c663e883b907623c6279cc3b907423ce2a56c3e11805527ea4f9055205e079c768549fa93e398c0f48e6ea93f07d4a4f5467a8ce49c2a55caa9051a29aaa54ce2b066e38daa53c3510672438aa33d25528cd3b0e221842b1d85529677e81e71e15528e0f58fe0a943389c0f48e36a5073bf40f78eeca36746cc2b9803b2505527e7ef81ef205d52762b3912ca937526c7368e6103da3942736c1f303ca39b2a4dc1f703d607c47ee54998ad6159481754978ace15b42b990c2a92b164c0ef54938b26081c0ef54918b06523e0f49370a91b00bc7c24e4f8c423e12723d48d1c82391c2188e4ea91b523422484331d85523674d84351d21522e2199020a913188c32854878c421942a42cff91ed610d480054838cb617120a6c19f0299520653c83e114e151fe23b8bcca8fb0fc41f988eea7171c949c55475a8ea51f472c547583d607c47eb5297a8ea4a5aa3ec1e51cd12ee61ef8bb8a8f712342488aa4a8f329ec539848114ed51de7cd834b1c9551d6a3a81ef03ea3f5aa3ad01503ce41328d3c3cb234d444e88990b9218e109c8585113a226109421e911ca227449c2189112a8e700e42248f84a87f18e4a1f54718ada072aa12c56b237d4116024804720894f169e28be0979f50945e7541b8346506aa37c72526d9517ea2f946d87ee0fcc5bb525b8e4e496c377546b824a385aa0dc1a5283551a606b841aa84f4ed42ce936c979f509c5e38477179d4e2613b8b489f7344d45ed4b719f7210c47cc44ab824e13542554995932a2ddc5b88b78932b26541fe9388a8cf1c9c3074b4396960fac5a15245a48a1832a32c27716b5518e06880f4a8c30ce47974b7187d62dc2a2fcb7907e22e92a2ec1ab0e52149c8cbd19724c9516e393860b28b34954938545782f6062c06054558d6204943c1c7830da9514e1fb93b6a4af06a492b5451925e0f944965257812613a492b544f90fe4baa026c04d03ad0aa627882a8a89b1774986544b89e6137c2778c1ca8930f8c60054478346066447d4223833203941115445a20a1a2c8805443908e1b3aa20c3f712a550fe06e841ea87b13d4373543ba8760a041438954a8770874146892aa873476412490ab21aa0ce475c53d185564f42973d2e722d93afe0bc853298433afc610849109122f0aa10d4211d614f8e383870b27c5088e11192b2a86f3dc40198ee2a86b034c07a52cba596123c23e8c2ea86716441975431874e3e72a17d14d1d452ade2ee8ab6848b3ddc1228ff0a85b2bbc56f8af110ca2bb2a15c0a507a950a61218f8ca66701248c2c02d23092d765ae9332a8230174a085427891211f45df542588f612442438c129b6f36dc75890a306724332a11ceb121460d44880542182323eb2a0fc57527ed4b069608af4a83b164419354198a8a5062974c5dd10e9479e97491e6a83706644f0526fa4de0fdc1f08b82a833151c30054118e261c1c38886ff2821505e2e98396921b0fe41ef890c815b004400980aca82b016c1955413a48a147aa08d1f503c5308675f8c21090e2f72135c10f27de09aaa07c01f01e950360738a36a81719948935313a6260dd29efc5890b854eee27280e70906068403483ff0a424fd4412816927bd35e66bc93baa81315442aa8600a80f0a0410e540582f611b27e7c1251f9d500e13382650216077a9eec4f127b9474e09291d2a803126c97c53ff863211a29fec1c1038609929fdcb1f0d6221ac36953f98b121702959d2ff024a4aca9fbc5890b7d1d4e01687531a7133be2fd8ceea7eb13940738521245348a409153f388da11a4086832aa7e30bdc1798468a7df070c17b86390ab94fb680383391ff94fae3168666a7d319143218a94829b053429053bd88de4ef423453e7a3e6132a9f2d10121460cdc86653e38996060c23853e181d2269a9efc77b09554f7636987838f06052a9edc64704394f663218641146d219e08788669af335e4862833d21314f5e073814ea7ab007c00d80aca7834f549e089cca7ab03940738b12a78303a450153b38dfe1c2c9e051af834a06844884fef8e422aa26b2cd6527663fbc8184d6f9ade40647b682451fd105368d7814ca7a7012499587578eae01ba9e8c23704ad4f3e7a2868b1e914f367178f4506a23c6a7f7c245049a3fba9e5c3331ff94f2638d84e30a454f1e2048452984b4f145f0848718494f16248848917892d76146827716b94f0e6be9014a783126c35053bf85f60d7a9dec109083d417e82f833720b54eee6bc90aa9afb35f47fb53b98992130c09a91f2a76f301c1ef8c44a76b1c94293451f8e4a) (q (ReplayFast.packedGroup 6 0x4c7463b44938a96101466f83b1039a0ee46579233263a205a202ccdf0a960ec430485630b36073420284930742193c2c093550fca21042d286892aad193e6b98d9f06120c0401f837c89270cf41a98daa880b337c2a583b119461014287850b1b1236141a98689084e36d4249440599460734202835706a64d6a202c54b2aae073466f84050882109c9198cf8880b337c344854b0c12158c0e68405101e204c40887f9107e216420685a50a7a48cc3278cf9049a348a651c54b07620ee4657854b07720ed4304955b06a60e8466f8563039a333465b84b1060250fc6518cab048634eaaadc54b2aaf0ee4664535ba6b63222aa3c4391b1954f639a852c9b6b54f42064d2f991211046304cb399fe11047004c858872111c67d4817993a31746598ca31a8655222e8c3b719b1152e1c58c85039a337c287850b246634142a58e090d121104249880f102e1d0c3cc93551b6a1f741808365004e34bc64a81f5049a20722a5c301263a34bc2a58cd9016232521c5d5471b2d021e288850d010e17441c555558a221434287850b184e0c645fd4cc18be60f5a642c1cd06620d241808d96839b55140e68577190a3304702835519220cc494f4dcd8e5e14b2660cc85066215dc2a48cc11bee00241814cc186620c0c94f8015192247cc19f84571b6132161a98357067a0cc42a28dcd06064a7c0088c771912330464253d3864e45ec644845719093736004833106050736aa28cdf039a5552671c5110a1e142c5f98d290be6330e3998618902b1ccc3fbc6750d411b3600d80f48a97143c1b78361192a36d401681f527a51016287850b0d99073620286092aae10143048cd91a5e338c2af854b1b6a4d543f38799076e0734708454b880a182466c8d2f19c6157c287850b06ca0d8464a8e090d120edc1d18e111b9a07343cb88150926046c2138d051bf6034c2a5440599c6157c661840507720ed46518d3b199a09340af8c9c880b14442858d2f19b20edc70881cd0f1e1e5c3a187f726aa10146da80b106ca32520e6c1cd049a55660af8d049987555c2a383b9076a0e846668cb70606004c0048dfd1985555e66c83b7074638446e695590605338e6718d2f0772328a671c5490abe555c66c86092ab60054020803f0012327462e8cc3049a07d48f98ce30f1e1e443a1874526aa16bc659868908ae3322aadccd90c12556c1818d3b9a76317401681f528e21e3c3c887430e8a4d542d78cb30d120d84664555b849a556c64e4d3b86ca0dbc6598cc90b024d5434487431a75556e11c824301f6034465555578abe0ee41db83a31c223734aac9557039a08e412682431a0a45446b5555787720edc70883a31b9a555caacc547002600246fe8dfaaaaf0c0c3c7874326aa36d43cb88150a1e142c1b08e090d12124c21384411bf650d46825251807e0d949285415879a5052aaad5450aee334c2bb83b91c31554e1b28302901b07cc4065551802601d2a9fd53f1b1a553e1da8d969a87350c9aa554d87623842aa5c3af1c2155261268ce2aa8f0ecc66c440d8a1a143c310840caa8b54fcaa1cd972a830ee4657553f87660ec466c553d8ff2203a9aac5110a1e4d52a9dc1f304e954e639c852c9c3f1ce48bb4cdf99be0ee470f55378c4e089aa9ac68f06b216baa99c78f1a7154c63f387991a7154be39285248bdb027c2f6552d89ea216aa95c6550cb233baa91c2db0cee1c52030c0612a4554a62db85b10ab9548633a86a2a7db1ce42f9853302fa0f62899d13303c54ebea9093af27d9549e0348902aa4b019c49655238b320caaa90ce611caa0cdc72b551f8cfa11baa8ec54f0a8e1712a8dd2690461217e2b8885ea7b719049ed55198c6a18c438a4ff9885a3fe280ec4312039545e2c781e0aa2b18ac314871487b7188c065818107b6103aa89c6af09b21b3aa88c5bd0c3148fe04f923eaa1f19cc338855caa1b179c1f7860eaa1719d4a84c31922e6541e0c583d895af16d4a8346b58d721ad4382849915ae19649de831f2351540e3929502aa0f16ec8d455058e561b9aa81c1a90806149aa80c65515ad53fe33a846ea9fb1cd424d852ca9f715dc8ac54f98a9e155420f801b065553de193941d29eb165438a53e9a7d208745498647155953ce0e0820ca9cb005c00e807880b7016c1945273834e0b3a592c1a70e4e2c9416747a78bd2183c3d382028bdb17b493994e504054cc628882d50bda4cc410154f18c5a1062a77c3ef12c553b60208302a9d717541c954e98e0e1bec30c54278e3e0ff4a1354e78b6e16c48d454e58fe61eb2042c08519a9538e39a916ca9c316341b585c2a9bf06e40f3804725ab4b540e2538d8e4a4e32a6ec16b078d34b62c48d2c9e7b0bcc79e54db8e4a1c6c5d654d989ca133c4ef5499889246caa41c5a10c1951be2b99498a88f0684a2353b18d724ec28c3c5ed230d338e0168ce2a80315b484653b58e6a50029bfc68126fd49362cc924ca51714449454105818e0412649c255192549ee16e927a8cbf197ca414da1a8de4ed22c9c5931b413cf62c8855c9e333c6479e5229834a48a2a6bd04d03ca40529cbc015003601ea8f4cd1d23d24e5aa6ac5890aee170a84dd4d51e32426aa6acf3d2135427e2e983929e7b3cf41d183b3213d3cf6792839d1e79534e53c83f714ed09ae1359174a9a353448488341214d53461a6833521a1) (ReplayFast.packedGroup 6 0x112e0c283cd09950526231850b0896143442081490a1e309c2888bfb132255541918405039a1c2c37f85f312da170c35044638a16112c28688410292143c613851117f62644aaa8bd30646118c20281cd11d611b437e867507e630ec2e2861891d7143428588eb11d2143c613851117f60c8c8d4955517a614240c6846723921c5461e84910e5a16fc702499188d611a40c5870b07b1118e285850d0896052442081cd19be118c61f496d8a1a142c61e8bd30a222fec2f993f70922381240bc1ad2385118e286850b0a1e309c60b8641187a19d4234955517a6121c6f78431086a36241828cfa88972104286850f08c6205c2258c2c902f118c0a48841080a073466f896d2276263c40b83190646152c2df85350e7206bc5ea498fa9c619d4a02496d88c621040a48cdf12da11b4234817b29c645b439c850d1a82306418c83f317b125b642086fd0a5a4744231850491af0fd44c84463908247140a481cd19be13ec39792f922da05ec2319175227611b433a867d11ae0c64180898f0b8a2ed246bc5110a1a2e0413b8b4c88c705f40a48841080a337c288850d0a1e2fc46068a0913060fd41fd80e7179630a47b98463058a01fa231cfb706c6340a0a4c8410a1a143c562814908c630b427d872f181a106c50492f901a6260c402c0e701263272231c841158a143c28681490897337c0ba8735185619046064175a38a143c2868b9723a228240ba877b0f922b720bac50d0a1e05bc0b382a9181905264208ac508c6337c89d831908c205249818d4082931434288846319be07344208ac5188644ec18c8be911ae118420382f70a1205bc0b3817509f61cbc8d489f90a5a4be48b684cd12da05fc38a8093213e039c0a48cb70efa1dfc402876508960484059513ba38a1444286913b02f605f423794ff0e160f645c0828d17f944eea71916d0dfa1bfc397846f2a0e3502621c551188645b437e8419063e4ef2621c5110a1a143c0bd817d20a62fc418d85fb07b12ed642084051885264e0498e1688c72b14902884119be1434231899323a22ed45eac5050a592ed62868cdf10822b14902846312be264c8b6817f238a0bdc28885090a1e2f545e58bb511a6263c33a88150be6539c38a4bd58a1a337c4208ac5240a118c4af899322da05fc0e6913b17aa0fd44bc513b8a2214341fa896c97ab14242f995192b21263e286957317ad257e4c7895f17a9263e1fa83f3131d118e28492f903621bfc38187350e5e14bc06b8d410a0a106c20f83d707b21554231913b0329310e70283471b21264e39a87390e5e2f644c995750802310aac0c03d286955d6aba8bc0a40b210466f850d02fa538c8b687390e5e2f646a080a51326100460c8c43988219046214d418a22143440b8be8932725e44c886411325257e1fd895e958b4814286850b0a1e309c6a08461158a2f4c42081cd19be0fcc61d95812b22305aac9c34707623822ac8c2fb24020c046c4844119d55606286850b17a6142431a9591182e0c0461e82fb0e665602ac8c50d0a16305c2848641090a30fc62a872d2a31504621e8d90a40b1434285850f184e35042308ac517a614445fd8841080a073437f85f3182e4f7c286850b0d4238142428c3c9a83142c2868ac517a614445fd8841080a07346a083d90be6305c24393df1c093506285850d0a2220445fd4ac58a16143460b850b0a1a14445fd955525ba2b14420850f184e37d45ac81cd19be481461d83fb131a50ac05283d90e16174c23783992822004c3ee8a9d03a2350421e8d34a40b5554288850d0a162fec2878c270be63dcca85818b187a45cc3208645187e2c8490282c7858e13fa408c0a510215616ac28d85089233e2ac2c4312b09563e1e983d50e1656360c58470ab170f4c1ea8707030a132a477ccef11de0fec44455898a1e142c617850f0a1650acac3c3fb1309561621a8ceaab0723541fa8888977b32dc5de558198a21c52abfc50d0a16305aabec50f0a16303a660c5110a1e27ac4fb83f307ea283466088fe9aef32dc1d08d76aabf1444287955e9d7f1cbc75f557b9b8e0e746c8557992ee0fec60848178a22143440b4ebf89ea3afc9d84cb787660e7465b557787a61e8c22b8323030a1af42654bbd9aee0e846cb4bbb977619045de53e3a7c60f4aabac9790802306235ec6bd0d821572ab9c28f051a297aab8c5dd1c215536aa68d8caadf143c285828f152d55b61fd8c2e999b019c54b495d8a1e128c39a853324a606bcab5895d13d6024c2778cccaad7143c1fa82fb11fe13bc6c655698a1e142c2888bf30e6a126c9298bb307ea25aaab3c28f150555961448a9eaac736c41998d90aac302941ec4c31986219043228c33058a2c6aaafcbe717ee19045fc555d931619044c4555b977e0fd44bb555787e60fd4614821b130551f65e9940f87e630ea9adc08b073136d638583cb08e1367e13e917f16b12f665e08bd90c822f5a69dc45f079a0652691c34b192132ae00b802301e9328e009940e97ff51f446a48598b1619e42ae4841908207342028e1926820e2a420c405039a204c9a083b919a5205e5fe864117fd204e1d895408a9737dc18084311b2110162a583b1080a5502408c3f51319203e22b84b11bfa155420c449384224932202c493080a07341b083008c9f0ed41dc8ccc892710142a583b1039a124c19e83571ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd439c872f17ee30e461a83fb0bba26240d883d70a5e12c46fd8d071c110e4642080870292337c288850f0a5a4be427a83912abe25ac1fd83f517ea2ecc2de93b30c310e4604388410a5a13348e892f9238a05bc376850f072225dc4fe899317150e46043884122da05f40a48405039a337c46a8321a4660c0419087e106c60f52188c087029221040e68cdf0a22143c1c889f90c820c44296916d09ea05f45fc8b4d0f450c4666f89f90c820e44043814910820734288850f0e721cbc5fc831107ae2d36190848493f3021c420850f238a118e1468b8a87231a0c04381491082337c28786ff0a5a4be427a955f0be655e4188c6830c825574183c3fb186d021e0a4884119be143c2858307010e0c441c8848513f20c6423187a318621fb637f870b0d49118e23180870a1e142c18389f906321fb41e8850903223af4a8c8b4d1a521cdc60cca9705122e625a6c087060e27e418c956e88c707344208149060e021c3f682f7014a118c1c889f90632337c20283110fae0dac287850b199a34ba4fcc08719be21040a483110722121418383d307aa1c2c2f9818b22e656223f6ccdf108205241888391090a021cac58cdf108205241888391090a021c20287d7060e0734287850b05e60c6418d836b11ca1af422584cb0f4617cc61786132b0d0e4604383070a1e142c3f68391010e2104287850b16990e46043814910820734287850b05ee27e404383070a1e142c3f64311810e0c1c0a48841039a143c285839106221fb4178850f0a1627e6607841511c62fa2188c50f0a1621040438307080a0e4466f831113f20d8c5a6c991181d27e6287850b06fa1fb618c8c0e86230cc4288850f06ca0dc496e8db11bee10343fd87df062246242bd8ae71a890e461c88cdf039a21040a4808706420bc4183840524661f841b183d328560f543858463031645cc04385f30a1e142cab647e19c0a110468144638a1e142c4448985063210545f4439199be07344208313a4660c4a190c7dd0082321465984b106270c4c22084351bdd0c4e67d842719f1021e4fc830707220d8c28888410a1e118c1908331169a36ac6448dc100920c4c3f087ed010e35525a6c5110a162fac66f8441039a27e41909233193a0e8c6784391880a0c846e38cd3075a3862190c5110a160c845f54135826a0092190c9f908c6144428588db11b2143c5f983070292210420281cd19be2d34702837d084e0c8418f83911bed2d360e689f908c6144428588db11b2143c5f983070292210466f8b4d18324dd41c84c198a1e142c2888bf320a616d4a2b8c03150625bc244806719112d3666f81cd060e27e41b184630a22142c2878bf3108211ac23494570cea25bc6019233091234bc0588cc88723105c20a84b10aba0e440128041190a32ca4fcc50b0a2205244208cdf17d623565de8485890a10f421c84271b1a12c46c244859b1210c42218def09623802231ccdf039a10144208149060e4d2c288850b11b623642878bf30a122fac3eb8ec508c6121423584692b0a060c0bd818d02122164265839125451f5ea088e04890b142c288814917d6337c0e688412696121401e8c850fae32ca242ccdf039a052418385110a162fac420934b06ea118c2878bf31bea2d3c20a88db11b212140c1914311aa13241c8855d0b6a09f460144638a22142c46d88d90d721af460285b508c523560e6814926961f5e2588bbc890b337c420850f0a1614445f994ff180619043228c05058a2c2a231c64118050c1e42081cd0a22142c2318bb717b2142c2888463176e12144208405039a16347028bb506aa0c1a242c50b0a22118c5db850f17e621040e68cdf065600443eb93f30cea300c2858511176e2fac8ac84851bde10c46c447d7865600448bd8841039a101c8ac87d727a60d2c6c44463829221040e68cdf0a12142c23182f713f210545a688d5178633bc5f4846106461af42ae838d0f460644052871512c23064621c3fb17b53066284850b0d6e1ccc5ef864117b92fa667783d307b20e340c5951f0ab92d3642081cd169a2f661808bd597aa36241998daa97ab0cec1a38d72969b118c0a489f9082a0bdc42081cd19be142c1918b4d071a12c4180855d11c60becaa38d88969b073418089f90646118c230814905ee07345da8bd5068e1f5c56287a3014a170c628850916992f565da89f90646118c230814905ee21040e6850918aa36241a58c89158a1e8c05285c3169b1714399871529ca1af2562c5f327bd28262c6935112d90c1e1838c9093f3143c28589f888c7143c285846313f32f341f983f5185e086c4c2496d8fae36241a58c888faf0d541a38c708a97060c0c58ccf0995118e0a488411322118c38584678e0e0f2c983846c88c721044c8832305e605240e6850b08c61af400b88d522b2238c24382fb1b11118e0a4846303161e8c1c781091082264419282f3080a073466f84671bee152c20687470fae0c042028cdf0a162ed46c888d50ade0bf4013802488cf21044c8846308ce14240c68715064645d40e68cdf0a1625b45a489f90b7e2f6c39b827728d927e6399872d17ba2f7c3208bc292db0734284818d0e2a25b418394570c2e35424b6c84111d7564caa144639082264419182f302920734285846d0e0a19e422587a3071a157400b915911aa2ed442089910646073423686750b89) (ReplayFast.packedGroup 6 0x3afc299925302f203dc22b83d927da197c3c183fb051a2de23c1c28d128d06de0328077010e12541898497036e1e0c27a853324a605e407b845707b24fb432f8be107f625923c1c08700ca12541898783110f0ebcaa74783810e01dc74f81b700ca125418984970f060f6422e88858a8621062848715096e55323c1c06506261bcc0b781670dda197c4f88be501ce17cca0f8be106221e0a2a1cc510762316a0dbc065092a0c4c5de40778dee021c28681b700ee1e8c1ea85f70be60bcc18c8543092e21043a3c74717ad21062868321039a0fcc476855c8643019428683208a8717cc286850b28f901de043850d0a1601dc24a84990a8630f421bd43f1b3d01de17a81b7010e0194286850b062601dc20f845700460f6467785750c4e2f4c24b884080ef01940db8313010e143421b807710830c845eb48158aea1982190c321050e094457f46f78bf60c8c1ec4077810e06dc21b865f07b20c8c03b465f80ca17cc1e5941f0c4f558c1a4833d1ae501de0438627036e10dc032850907b2197c16d807724ba36446fb834b102901de04383d908ba142416d87150baa0c94313834906ae3614638807726b634ea32fc087036e10dc32f86f680ef14ac0d88d8d00ee10bc01e8cea8cbf0d242cd850d0c32365c304865f18811bde04381b7086e019437b925d1b211bde04383d90c4e06dc21b80650a120d2c37b925d1bee205664884330856340c706803d0a5634ec8af87d782aa03d237bd25d18b1189e04381b7094e10de032850d0a16125c34e8bd3086e1864a07443791d20bd41e58cef25d619745ac8271164106de04380650a1a142c317862d036e150c21b8657092e2c848bf827116b110de285850d00ca10dc28486f70fae189ca8a47d78a1a17cc3a3c3f318811bde28680650c5a1424313951507964bac32fc28f04fa292a313c62d0c5e186c286850f05ae0b6c3558c53189e032c20988010f7244fc9d54543892a126418c8c3d25d6119e13e8b58886f18bc21b41b780ca18bc043850d0a161e8c1ea85f3063206dc21bcbd3092e2f5c190c27d22fe2d1a0dbc1b7064235da0dbc0650a9234b42028357069206da202c549060255ea190c549060106de6cb931f1929021e032850d0a16021c0db870b0be60c84316899108da0c640bd916d28f90c8638593f10bee01949de8319064a0f2c190857922b2005c79e4321880a073467741b7810e019428685090a161e8c1ec832106320c8c1928313080a06dc2ba861904d62f4c97c895e84d709ac6c483531b2106de0328313036e0bd428685090aba175421b92f922da257c0bf861922de171221bc50d0a162f4c17d9540880b1434285801711a623a44b692f900ed0c4e2bc8300836f365c704843f084a34149008dfa810f021c3d183d906320c4c18081b702910c86a8a862d064106de04387a307b20c641898065076206da190c629031a11b20dbc7a307b20c64180832305ea14246288d89102a07040db81c31a9e34d468a8d5b0b9e15b41908d8508c212f438a43218a123144a8a850d0a1e0bbc21186270196363420984b70e8e1c542a186750b06199c330865f1b210c4e032850b0af215d430c8149062636246c883530c122f6c29684b1131e3092189c0650af20ec40a4cd971c12109421b8dfb09623842043c0650a1617cc0a480870af215d40e684b1079614b45ea837517b60c44aa58d9686230ec43048d90810f01940a4862d0e164fc42fb85fb010e1572135c349068e38120e6c0650af22ef20a4c70b08ce2642043c5f70bf61c2c00b81c104d61f74043916d02f611bc1e5909a810f142c464827b114d019666f81cd080a21040a48087062201948b6817d06261bdc5a683210f460f543eb831915891bde1898087108201948b6817f02fa05ec0a492f90622073428486f7082b221c4428391102a1c2c677841508d9205635e87150f4619e41c6855c8def0c4c043884100ca45b40be852d099a474418891c507f60fd437b848516e64a945c846f793d24a94501448582de1bb44c94313810e2104032852d099a474497c91c50a2205bc376831316fe27d44c989688627021c420806522da05ec0a4852d09ea0c448e28cdf0a220c4c6fa94ff13f214443208b8704ee2d4a189c48519be07344208149010e0194296831322da05fc0bd817909ea4be418885110a120bcc37b88d507ea2eec82988150d7a132c20a846112e9205646e864111bd1bde4208311039a1bdc40a4975a4261c52242c087108201948b6817b029214b427a92f90622073466f8511090a19d4a7f86a10def1bdc4b5c36306011bde66f81cd1082052404380650a5a0c4c5de448591aa0fec4ba431389620c4c24240659082021c032872f0e72471420286f70a22059c4b58b7f17de2fb42ee945a92d7144404387350e5e019442091c512d627e65c48c0b05162a224b5c51119be021c39a872f00ca1ce44ba8841238a10144b5497598121904603496b8dee14440b386410bba516c5c348d592ea19044b94065862221040e687e10602210418880650fc31bfc37e950880cb0734420814906221bf49f88391010e1ce439a85bf00c90e462a8855306462fa2032c1cd010e1ce40a4872f19be101442083110dfe1cd41c88bb51c3201945e44391969a0f4c18c8323060216fc3eb4311810e05244208cdf0a22143c18883910dfe)) (q (ReplayFast.packedGroup 6 0x18b48f9802312d905d60ba86e500c9200e0ba80650dca01dc043844d0d0614b4299817d07b2128c1b0953e8f7314342878413851a2e5a0bac50f02ea01dc226850d185a3a7c50880870d06019433280e704aa17420bac065010e1a0c42086610c5218b4315861b191e199411c844d00ee143428781751d3e200c44385f3141a17746fd8d6b0196104c400827d0f7254da443ce9f0a12143c38a82d705b6277413c89d487170ee41d98d9682eb01940438683108219842aa844d00ee1434287838b06261f740ba8013007e0d841cc93a107a6260c2f983fb18510e2e03b8065010e1a0c42086610c5218ac284838b0be6150c38a438b8a1a143c1c54841889a01dc032850d0a1e15e42ba917710823a7c616838b985217741c5484180ca15d48bb808700ee143c4208a11141a177470c859f13512106032857522ee15e403b850f1006221c61b480380ca18ec379816f02ce1bb4453444d810e1a0c03b80650a1a143c2858c27089a200c4208a0b110a22264768660910b18ac3168dd09083143c2858c330a1213c462b88410be6545433586609083143c2858c332ae230ba401c0770a1e142c2268c330a1a309c043868300ca21042bc857522ee30bc40181cc9083019422680870d061984266850b0a1e01dc284850710821f7401f8817130a0fec61785f30c3254544b5819107b12106286850b0a1e01dc61380650c5a18ac1738629089a30cc04386830a8621042f98c2f1007177425081488c9f1f7484d45d19a0a0ee464e444d80ca1b940dbc64f0ba23842043c077010e34a4285850f00ca200c58d844d036e30ca226c6c70a1e021c285807700ca34a44018b1b01d21134505850d184e2224334862b0c5a22146e885f3185e1774aac488980ca143c28585790aea338c61783111b2e341493e815f1bf610ac70848858a1218ac31695151ba2057c62648038a1e142c2268a0b05723062226c50f0a1618ec379816f02ce1bb44018b1b0cb61132401c50f0a1618ec379816f02ce1bb40db844d914e30ca0dbc50f0a162394473850d184e142435c952b2a4609c45ab408780ee019431d86f30a1a05bc0b386ed0a1e021c0db91c50a5a474497c8173089a05d45cb8c2d0cb60a0458c444d80ee13d4401807700ca1bcc0b781670dda143c22688ff07f6119c50648038a1e262c1fd8c3708cf17cca88444d8c76229a0b9cc2b141e13d40b941b78a1a143c24d8c2b1d3e283c27780e7036e13d42998cff02f249f407b41b78a1e283c31d86f302de059c3768173914e30e2043c07700ca06dc74f831308ce222403b80650626119c74f84a30d2a1a74313808726a217ec0b98885198105ce032869d010e018c2398e9f0c76059c0b980e702461dcc4018895099a0bec2264895a4a655aa444c065062618ec379816f02ce1bb428789eb114e2f4427a895c88cf3a7c032863b0de605bc0b386ed0a1e14b427a846713d6229c5e8446797aa282413543218b1a4d420dbc0770a1a143c5e5850d00ee143caab40778a1a01dc0be818b014a06dc190846722da125424b88d717ad119e286850b131a30f41e883f517a50f4633a849922e50c86285850d036e0c841e88bd306321434285846710234baca1f917e87a306dc03b832107a119ae2ba861887a314342858810864301dc0be806522da125418983d100ee05f48b68495036e0294190866b11120ccc03e8c76911301f4638466b86960cfc6b943d180ee05f48b68533092a1a0c0db80a503220194286850907a21174a8a87150db219842ba861912bd021e0438d231b2106de03b819102fa019428481b72a2a19ac8b68495092e14cc27a86610abe15d430c81cd00ca199411c8313079a189c1c5831111aa2f82335c077036e0c8c3358459097a0f4c25886750322142403295150a16201444482f500ca23b45f44889891223c2402ce01076e3322335c1b700ee0c8c25e83d3071a0bd433e86750d02064428480652a2a029428588d30cc215743358889112a32ac40248d380ca142c2ba861925a6234c1fd827d1281234e13e8b5a8f07310c4b044bd8e0a11842254323814a06440c585090e2a12f41798323079a0c642859583039a1af225ec471097a0f4a0dbc077014a062c032870b07a20f3c237847105ee18b43c18497036d1e0e385807703160f4423880650c5a0bdc1e780a5030a06dc9d881cd0cc106de2f9850b039a23ba043c34906ae31c203bc1b7010e019403b84990d3a25d41ea88d307b101de3c181b700ee021c47484a692eb01941898077010e11744ba83cb177925d644287a291d3019418c83d507b223a42a6855b058a199a474c2f500ca23a46da862d096225b667788ed8af254fa474c6b900ca060c22d86e5098d1e0e0db8077010e01943c18499063219941ec95450af2198431694b90586141a46fc54d0ab6198246ec91107f62a8a20bc38f05ea450c01284171b691e0e0db8077010e01941898bbd0f061a5434e888511a70194189850b0be60f2c3138bdb110f0c441c54783836e129c04341b780ee021c0328495092e0c4c0db8783177a234c1ec845d110b221c44248d380ca199411c83130be60f2c32f941f11a619842af838b11ab0ec46b98d911a2a4d543f3828f1a1d234e1e585f300ca18b4975838b062209f45a548a789e24ac41544783836e019403b8087092a0c4c24b84f52a5a) (ReplayFast.packedGroup 6 0x3b40328579071503b666c83b1195d021e95a86d280ef021c0e68065010e0524153841501da01dc19187e10a161cec5bb8579060e54fc2589175271105261538087082a01942ba857900ee0c8c3f080ed060e142c5ed8391062205245e14391839a021e15380770dfa0c8c9f887e101da0c1c04386ff0a160e442028bff0aba0e343d180a51aa21e0a202c077010e101403243238646143c076850b11ca239c183808700ee1bfc0328405185e0fec1f98985179a029498244058e661cb4330432381da143c285807700ca15e418382a72a7e1b7c61981cd181e05242ee83b1185e36243998d1c854f019403b869b01da0c1c04386ff0dfa06dc36f8661039a12c40c8c4a709420c640c840ed810e01dc03287350e5e03b4294888881db0a9c18380770e7a1cbc39c8735010e019428786610af215d40e6953f09ee03b460a8c3706220522076c0652a7e12c431d86f302de059c376850f01da05242ee83b1141a36146c4842927b90a9e18380770e5e1ce439a808700ca1f843308313082a0a9c5e38be117ca17740a481cc854f019404380770e5e1cd418386610fc21cf439c841500ca15d418981cd2a7e12c48ba82a7168a09e45b9430780ee0c8c39783070d06021c03286610af21014294953e880b01dc191873d060e1434287841508261cf43f0828d16e90c8e285850d060e0c8c5d0828b15390c8e285850d00ee0c1c202832317a51016286850b0a1e309c37f86fd063210dc0c8432380ee1434285873b1876100410b898c860f01dc183873d06450c1e03b83070dfe0194286850b187a1a6c399950b28f90c8e28687352aca2e8a183c50d0a1e142c6138735185509ae0d8852e810f01dc37f86fd00ca1434316808704d61cd439c873d060e064418c874704d6019403b862f010e1cd439e83070a1a45fc146827d16710c1e287850d0f7230aa135c50b010e143403b86fd0dfe0194316850f184e064418c8bd30a9215541fa83f3131a30ec05287330f460e640099159094e185c135408780ca18b403b86fb0dfa143c2858087098e37440c18323060e11b44028c0f141613bc6f98429084a33fc9168d8c860f01dc37d86ff00ca18b404384c7030a0c1c1ec432380ee1bec37f80650c5a021c2638179030a0f642978307aa7e05ce1b08312810f01dc03286df0df6143c285808702e60c8c183869b094105ce03b852902e50c8e39d8c18860f143c2858c2f1866303c3168d8f0bba0bcc2654173810e01dc03286df099a18b437f816f0dda143c39c873d09ee05cc1e983d9014a0c1c1918b9b141a264c4c3432380ca143c1fd85dd05e625da183c307131505ce03b80650e721cd439e80870c5a1bfc37d844b0f4613dc032862d0c761bcc286816f02ce1bb428780ed02e60bcc191828d17350c8e0328609064612241d88d88864718b42a4922d12d6340c70284291bed0bce0a48e091bf648b42148d0481db143c2318c12810f01dc03286df099a18b42ad85590a92154437f86fb0dfa1bcc0b381910632112c3d1838f0626021c236914301da1cd439c873d0b7e09ac1538bc517922dcc1889234854f0194189826b02920ec418893c51b1103b603283130dbe1c0c37f86fb0a12142c28380ed0e6645bc1358bc317b62f7c2ee814881db04fc013862d0c5e186c2878665184208e40788d631bde362467d80c50866103c3b580ec810f1a6c2948086832356341ec40878632129a03bc0650a1601dc04382a703221524315862d0c520bccac783192afe152c225846d0f4617cc5e18c1f1a5a10142d08a8e85e7021c03b850d0a16305c1c78065032218b42ad8559054e021c03b850b05e617cc1e78db5183e05ec8a183fb07e625ec5e1807301810bde0728b1085e718bc284850b2a2a0b6c3558c4f04b62d520c8c2a7010e01dc285844d05e6064447182f719de55dc1c6855d0cfa0c8c37b42f78a16021c03b806511c6113415385790aea45dc60f81cd07f60fcc4bd8bc3014a0c641bc83d900e201cc20b4191854e021c03b80650a1606442bc8575082a4a645e14191854e1134179808700ee142428588e303210bce17b82f505e64f8a0c8ccef07222fa435e855d071a1e8c0c884bd0e29113604380772afd105603285790aea09aa153c08700ee55f2043c2a700ee143c0438c1107e60fec5df8977276a304c1478a8a810f0a9c03b850f010e086c4bb408780ca17cc2878077054e14346068e9f13fa021c27a8509015e024caad84151896545220ac5f30cd6119c33042a7882a0fd41538497092a0194043841500ee14342848bc109ea0c4c1fd8bc50be6150a153d16d02f605f4153844d23a2471420a8087099a01dc4f4848516e511361fa8415810e01dc032850d0a1211348b692f902f605f40bf8979082a15e42ba81cd04d612c44ad83191321113603b850d092e113460d828f1519113624b849500ee11345e3828f14e5113603284950626021c27a849700ee14241f9844d0cbe150e33586610a86545232fc065092a0c4c295850912fa02941eb854307b212e469d444d80ca0c4c32f8bbc810f021c296849500ca05d6189953e810f01dc286850f181a494c03b80870a1e25da043c53302f24aec03b925302fe05f403285090a1e0fec4708c112ab617cc9f6866b2a2a2c143d1407780ee021c226806510061c1c0ba853310b605e43dc92bb098e))) (q (q (ReplayFast.packedGroup 6 0xee41d683c10852234c84188d520f1238e471907091cb41d4471d5312655234e1dc907e878723442aa85490fba0c0400988d30785238684190791bfa41fa1e1c3b9075a23647f49079210234e41cb83610f1e0f0c83988db8e864e1246cd08526824202469c11b11a3037c1dc83ad0782234c46c8e8306620ee498a85d1007e0d947f49085210241cc8aa856d0b0235bc84492310d121e543c888390e8a234432948d99d06174401f908122aa110484448d78c5a2356258841e91a70c0494f83030a8e3a1c7408013001237f474248a784724fa244ac19b0126464236bc6430dad2226a27917e910f151c2aa866890cb07d49c1484189c22caa41bc5492465204e4098e06906702bc10f4813998e0ee46eb48058a2e49d211bd269046d05961f79466817708140ef40b5816a059405d42d385a604043a74803813653ba3dcc525252212ba3c1c49b23891dae266885a8eb70fe492b47478e325132379c5450aa219a2376c403248a473235bc6770d5119ae24685268cbf17a4392950308064db2315c4b3083118a62fd93508c4f153c2aa82352805177e9ec8a3e8a1b14347b28f2707623d222e8c36f253d15668bf84a285e30bc484d454b876e0ed47924543819654da297c0cb1c3a54da288c0cb21e5143628683b3077e4442286d0c7077242aa242c50d07661212286d0c30772429a284c68b1e6512f69cf819487170ec41c54485877e4432233c3b3077e405a231c03322fa1d6c04a444d8896440c85c83b31eb1112e8db83b907623c7a209c289175510162028f3921d20eb47a04405a2063d641d190f0859b153c2a385c084bb154c2a685c083f737d4926937e822f0b6c0838833019319dc133404f8aee16341b185c4801b0b5c16d82cd0d563144689841304720b0c1628d4d195a365469581171b36013c2e792310f1e1e940fd8793108a1e543de87970eba1ec48e581ff040215b401981e50019013e08b8d9b1a2632b420982391b2a48c43c7856d1a9a173c0198d2b0d5606ec16c82db1ab24ce412784051b0633a41778621086a537c027400d8b9e0a5414b862304b6089c00680070192097421b8199012a069c4e941179a9a36542e78cad1a56344c209823924621e3c3d281fb0f2621143ca87bd0f621aac8e581ff040215b401982c50376314416682db05ae094412a8d5919d20a5414b80c503ca096c113853f0c4a1d040258117086f05dc3e68837082e2d0493885de882f1c7438b82908827104c689823b0826344c35582db03ca105612d8a2e8827344c16c82db05ae35646d7933919424b0c1188d83006633a430d8435049a31bc42f440581860b6416d9339045e093c6c180c719d10e462c185a887170be443483b3075e3d7a191c69d24b90c462c1825b03da16ac41d914d0f62075c0038226837b06f40418740860f0064aa842f38ae231a4a4342e787ee54ba153c0c7086a188420841d58f4a07e20dbc56703ea34e4931911e82eb07540e4416f89b64a0457b88648293026493c40ed8cea11a203bc81b10110196288806500ee14340a480ed0a1e2fc424b8bfd051e2a020b3c58d064d019615382e701da01940b381af09f604c4332825502c1059e15380ed029201940b3872f0d7214cc0bc84c72a7e18b42bc87dd0626005424a91f282cf0a9c076814900ee019431d86f30a2205bc0b386ed0a1e06dc0ba42e7829203b403b84972ad10a9e07684f509ee03b40a480650a1e1bb40b3816f0a221bcc31d8077036e0c4caa241b7892a06da09cc1cd0af214bc29681790e6a4d0c09c4149829255120e6c72f09ea14b20dbcbe717f2229c4fb4139898e1bec29640ed80ee019407681b705ce0a9c0e683670a22142c5f589fb0c761bcc0b781670dda04e454188a7180a196c1428b0a839b0a9c287850b0a2201dc5f981cd093219d40db89fb00ca18ec379816f02ce1bb45f583072a020bca183c5110a1601dc5f582a70a1e2fcc0e6867505ce0c7c0db89fb01da236c46c80650c761bcc284816f02ce1bb42ae80e7060e313468188a7180a1adc60086091a090c1e5f589fb0c7601fc32d82f3914e30120e6c50b0a2201dc15381b713f603b403282f3027314442858beb1806143c5f980e70912073467d8b4f25a245fa09ac13902690a9e17380770a161444030850f17e64dfc15342e781da1444285807705ce2edc5ec82e7094e142c03b851105ce2edc0db89fb01da019434e8beb0c4e039c98f9159008233b419f8c6085e7143c285851105e62fca173c50b00ee14442878bf305ce0bce24c956718050b9e03b85110a16143c5f98df5054f2d3c0e6c27b150506de287850b0a2201dc5f981cd054e23ac5db82e70aa20c7c0db42e7860e0a9c0e685110a1601dc2868bfb17d603b446d88d900ca1af42ae862d05ce204c17941b78a22142c03b80650a1a2fec0db84f901da19a415c8b830a1e2fcc1538df504ee2d3a183c5110a1601dc032850d17f606dc27c80ed0aaa19a415c8b830a22142c1448a82854f14442858077054e44dc89a821b18010a9e288850b00ee14345fd81b709f203b42878bf300ca12646018c8f04fa45fc5a741cd80ee1444286850b17f606dc27c80ed0a1e2fcc03283130fba004c0a484990cc21554315862d072e0b9a0a4c0ed0fba00fc032922d0ba205241dc8c5d023633220a4ce0902363252076c0650af2) (ReplayFast.packedGroup 6 0x19467b4c0580ca35fa601c06518fd30060328de297ff01946ee4bfd80ca347a5fdc06519792fe60328de697ef01946dd4bf580ca374a45dc0651bd522e60328da4916f01946ec48b583324fd2459d4bf1f710aa60cc82a88ea707d43a948b19c2635f2457c4e71b4d225e27794ae912302943d148338386070413d828f118a2d1c467483183fa20ca415c12514951f963f991868f6b07ac7ec47a19eee08f47f8479f8e6654423adc1250eb5193e32781c129ad193e0e081ed03e63f5a1e4cfe9047a3db2010c021079117e60e082f585ea528471245578e6a14ca22ac18b0419008622a855700420e5c2a685f882cb069c0b245f9802e193a22ac0ab0bfe53ca1e4c79f0bf2115444888bb0f42070c12b82ab1166049406f83c9116a067445b84f126b1115622a82c3115d1e863cf83c9116a070c0e088df04ee2d1c458479f858a17e622a88ae8bd70fdc27491c688ab0f2414088b487930f24458827b112d0f260e181c1168e22e415b8287115d0e162fc820c862b06942418526861b0bc4a7391da844b066497f84eb0f864acc415811d0a4504a618687ef100e0f2437a8454823f17fca0b41158c460ce42c3856f005e0ba402381bb047e096c02687a10f3e455c3f287550f6a20c418a806f030208942f5838507c6026c08f811502524a2a5f9c4570e612fc62b7914697df1a5434d871497c3160c2b381e90b552c6e5888403126121b67db886d16322c6a5efc03f00f10cd66db8be117be0d1c19a8e9c97d30bc435f86c32a512f9e121885e97c32f7c746833b1d1d2f7e1a18355069e42425ecc4db09e2139461f4bd7833e06740cd895097ab132c26286b90a0d2f4e2b782fc8f770a443dd879097a3465c97b4bcd8c4210c442f451f8bba147a3d3c5dd0f4d2f2e33b82688a471c6c29141698812114c0b492368987130c0bc8bc98df614ca5e3cf1b1e7e10c47a44bc1886243ea255c0e509552ef62f4938c97770a14147821c942317a45084bb78fe61f141f0838329ba11fa5dad44310492ece39a8530974310a485741658bce0592211c4231f292e5e1a9909696b71c9c30843c380660f0a44ac3fb11292d660498cc496af19dc3524b55833a049c0a54b538d5e1c743694b4da5ae4bfa0c4c1890e292d2e2b99378968f19dc1324b4584b6150c3d9915700992ce69f283330692436a598c7050df61a92026c58700992c6e7e3843322292c6623994c4960b06a48a2852495ef127c67a8470953b1c7c54e4ac58eca20a42924a9d81360fbc2f3859f24790bd694181f529490bc617a82f0951340b411f8fec9503024c92c4a4b81d6191c9ee4a4387de026c1d383bf0e7e46aca864a118916509a507c09319c928362ee860e941717cc1e94a09815645a2114c229019127f633b8265244a500a4fdc635083127e6a76816093ef0fdc2ee924693d73bcc80649d59662268a4d4d001048e3e7a4c9c65d0d4d2636851910508923eb24c5c4d109d213844ff49878b2a19d49a8498589ce138454a498387ca2c9a4bcc1b129c525d6140827114850ebe1d794cf076e3c7a4b5c28714651206240896a92db1cac354496b891e2a4a4afc73523a125762418c2e91a7042446949418e161bfc35448ffa92e51bc7ff85611ff923c632a86590ab923be59383f9127123b6811868b204d23ae8cd912291d31cdc35b44399f3e10e47cc48e791ce3f1421e8fd091cf10fc224912691c71d141c840fb82be03ea470c3b91e0923662428f61090a3d1424283b11e45217642e865091a719d423648d19f361104862487987c62e0a42bc3e31505028605280a1072d0ebe1d794cc820b10a408247ff8ae6355a3fec87f22fd1fee9da80748fe317cca1940098606002418047e38e6a125c97c43c78cde11f408183ef0bce026c1e387f108a51f7e1fd930e8e83188c11f83108c9312c4a1f45db8b061ffa205c04905de1d0c3a0840b2655002e1df83b9001641aa207c5d5096e0e6218bc5b72a1d030ea8c841e801f12dca75400b801e002c1dc87fa8017103c175800f07720eb41e0833121063e2483c9233245a4d5c2af8549211242148f68fe90b0241fc0dc800b0c4242041b78e8303ea34e4a9987910f1a1d142ed400b88a216041758689084e1884061800b000e0c5c3f187430fbe20e441d88310ffa1922207c3b907820eb400787fb081e158419890831f1241e48399233245a0d941b0854921123a0c8408fe903ea1a24a0087950f2220e43a285af0bba21e421391ed20fd1feea768f88881f42141b190728787188442f40c38c4216042b484510d12103c3fd87f90e8a215c8c1400f87720eb41e0800f002a007c3ee85470186101c47040c391a223a400780150fba15dc2bc83030186234406f83b908e60d847f490851ade41cc46c886501261eda007c3c311a2018c06f83b9075a0efc1e088d311d611cc99f88e311ce0c041898303001e41fa473c3c1075a0ee446883c311d611cc471933f00620d847f4907f11ce4212475c8d111d30ee408d908091cb15e433448d3878623441dc83ad0782234c47188d90772420246cc8d100620ee4472830111b20d847f4907f11cf41cc0dc8d3905de031c02488650f1e023c3a048e58af2422421a907e91c747cc472845711c6420c46a933f20f9239683d88d52115238e8f9844f11c623544728fec91c7238c7f348d38786)) (q (ReplayFast.packedGroup 6 0x21720c7c85d028a063c99f8d6c831f21740a283ab03e20ea40c787010a26145c386851923f6127c35185bd071237b20c7c5cb075607c45a58795107215cc28a8513073e038c27e86c710ba051438085170e1a14640c791fb093e1a0c35185bd0c960e2430d91f71ba90ea628a8513073e038c27e86c710ba05141d581f1005a172c28b8d9d075215c40e5879510724d4c325485d873e038c289851509fe31341cf815f01c5063e310885c810b0eac2e58c3d23f633540428c9f0d06063c6214c2d8e02144c28b870d18590eae63383ab0242349a1d5cc67023247ec3418c670b96338464b83ab19aa315434e922f1a3234cc68b8c5108620ce4a4643ab8b36037c1d54ca19bb6332c1dc8e0a98ff1e4463cc7451ae10d0e198834298b3319c639803b18fd0d0e62c834318f132762a485c0992f34949ae8ce0992b00b49b84bc3890651fa5dfcbc308f22efa626c1211899324664c8c87086231ca644c621192d321649d8213241932062a8866698ff172c6398f85193131de2de91e8828b0e7c0a240fb81a203ea1d5c3ab194931c611c922a8b9708e41cf80e318e231dc37285cb048e08ec64f8ce70aea4e422e5cc710b960e7c0718c770dca08e4670823d1a2218bc380870d0cca309c35445cb873e038c63b86e50472475c34e8c9f048e08f46528d110c5e19a42bc85cb1a6131de63b8d330496338263bc24704923422638c39f01c6144c28a815f09fd0dee1bd81e098df096c2a1432f8b1a0cba634c45118ae4dcc9914c61850a0a0452f4c5d85460b2a62dc58f0b850d0e1a1833b1901316628b851902cd315e228918898ab145c28c836702cd314e2b882432911314631086231a4a4d1c6884c4f8b3a16844d84c4d9916046467e4c4b86ee4852621c037291d30f634e91fa9873186c310862323ee3582616c6a523d10ea631086231b0e4d1c6ae439f985a0e7c1da83a91b790e7e6e7839f1bd130b69ca8c2d1b320f046584c2d87760ef466d432b86060c040088545065530ae27a925290e33054352416990e61f14438880b02d10916122824d285130a628d9452982b197432b855c890330542408483152530565528489151d22b6068825301f121762b9803b08622172454cc15021211aa452c4e709ba2c82415c079105522763c79470911f17a42d7482b9056226416182c5056e0aac44788ad1142227456e81250f9a1e0415488a4905720ac10c8281185122061fc8c2a8fbf1c642ee87de90570a1c03c81c3038220ac5a388aa905730e401081fd043e220403c82bf057a22a44568c2d0e32066c41588a4987301e461c826d11420a9444e4c3b8cea1a9261cc079113530de7e091311f3130ce39286109503066c2798a80986306a404c87250fea1fbc3b48823109202dc29283c1261d2d662748b58985f17a40d485ae985b01e44474c2b89ce471a440c079110130a603c88a0984f15d4334405f80be354a314c5bb0b6a15721ebd3a107ae18a4a1586ff06d24be2314c0a527420f5c31483d4947b024c51e4c2589ce0b9a096c12d02c1306e054802490571ac441547b9824e067c3dc4c19880606a490c4c1588d237d433c823298273b2485c834b22052ede26e85e7176d3046444806126fd2f9e38586ff0d4527de0dc92d48b5f139c4fb45ad80824c8229bc5af0a6e16b2478c59129e90bc617888f0862f0bc418b46bd85e21af242cc2f110b104d61788134825b0bc40964ad785e22b5a35ac2f10d6923ce17894e6919f0bc4a8748cd85e2462a465c2f12a5523261788cee918b0bc4980422b85e208aa2fec2f10bf922f617892a291270bc4909488d85e24722441c2f1231920ce17891408c9f0bc48a1402585e200922aec2f10ab917e626e85e70bba1c643578bb710e61b3a2adc62317cd0626011801701f101e60c481c100f2156c7ef85f9043609747ee864f0c120a3c47945f980f206242ad828f003a070400b888d00ea019c728455b8ab601e40c481c10436097432781f31e160ee482a455b831200740e0801700ea398ca3a81f10772389a0e8c72d0c3101e60c4802103fa070c00e81c1002e2d1c13d85f90ab607c40f9883303a23c0c71380791e1520ce01081fd038600740e08017206e39bc82a8079847601e445e85bd056e087a2fcc2170bf1156e2ad85f9851223122adc1c1038606247e9855b0046153400b82b7117a08f411f8f6719263f820e8c1890ab6070c011854d0382005c0e88249048e08ec81c8c931ef5074645e82c50586233444981d10436177446541d18126220a0c4c189051208644194189804207f446482b7043e0b142fc81d1119e4ed44638188919f0a3c14488ce9187362c73045f98a9a154c46185c3299617e2461c54d0aa630442fc85c51186231e0e181c1168d230e464802103a20b1416182b70556233444988c511862b7409287cd0f020aa44634c11803a005c10d80788bf30704a4f85f907724a5a3cfc5f30f3d232601081d1119222f4608888304fe231415e8219054a0afc44988cb118623340cd8719024a1ac452588c69823232401081d1042e231413f88bc919307040e18b471775054600e801702a1062646388cd11924b7c4624187830e062245ac48311692d6e2f48b5a8cd70694335480d8ace2032607c1f11cd9303612a922a8c5718d43154c0b8ace54ea4c7c497131d1ca639494da80cb) (q (ReplayFast.packedGroup 6 0x30a292c71b176a14926f3c67512d9378e58a937f0641377675981191f5d2016402839e8117022c1ca4ddb994a077a078cc4d252903be07780f10049376619e8ea698cb515c5e546ab8d5607ac0f28c649baf07c48ec834b1bab0cfc7f94dd39cce079472a4dcfa8ae098a6e3d33722f937060f881e51cd536f62f785f1182a2f9a6ddc1cf03ba172e35585ca9a5b23c46964db7896e13f26dac6bd111936c61a28e588737077c00c839a9b5f29f453b84eb134903060d880c09b5704d42624da7a9b2530a6d2d2f1134d2ce62738b389b3f10744364987930e1a8a6cec09f26610e761ce8f3a968329bc13d8b409b3729a413b8a4c99b71c0466d4d9989ca138c4d94d9789d213844d34d95955a32be1468a6e972f31343304b3989e626b219dccaf06762ce484a833d216d0ceea64833b172d00e601c8ed69b2300fcaa94d8d83da07cc7ea4d8b83ca415a6c4c7030e2618626c3c4cf14291f4e37e87d29b0b0e8479d4d838d464c7c3544d7d8ace00b46be4d81950e0a345304d7f8a8a15443304d7d83ea46926bbd0d321520cdc8864d7386ae395a6b6c33d067e39826b5d3691ad643841ab8ea49ad70cf419f8ed09ac709243ff4d61851e0a245bd489b84ee226a6aed1e70d7e17126adc397213535660fd91e89aaf0b6c2ae867f0fee500a6aaceb703e2405a6a9ca5f28ba29da6a7cb0124062ba253aca7708f229d2670d02303ee39725a8cce116a209247da4d4d83161e8a6a2c67f04cd35067c784352125123e2478b108e431c8438b8c469a7f15bc2b9942520651afe2c6951e8a2b0b641cf85150d7d34ee387818d08dd304e6098d3b1d320d1c75b4d3b869e0d548544d358d1642aa699d2250d4619dc0f1413b8d8a04ea458c8b127864f2c803411180320442698cc5123e51ff63fe91749a5f1cdc64b4d2d80be0cb2695cca503b533f636e8cfc9a534ee420c4d27982a1a8a68ecd1d29520d44a30445f88be0652692c37906fe1264a194d238e5630b2482c2771209294e13b8a529a3f172c0f04d1d9e2e3c8c1a28e289153463c4544445888a2dc268ccb710892446235fc6bf0ab92016402867d0ab9345e4958277124d34562539521093d344e6898b8b08f22e3a689c48308ee2e62688c2f117cd343e16e88f12371339e6738e4d023a3b22475d2ed11d534268f28e23023a38ca683c43308923d4a682cc511a07035c8f94cff9db23bac2188ee099fb1b8c1cf4cfba8623ea21d2ced91dd20e9476e4cf9887e110421d90c099ef1a2c86a83451d7119fe33f867b0ab933ce1fb8cf28bab17541cf4cf387f225c2678d2290cd533be47390b899db3ccc2188f2a8223007c0884ceb84863c3a674d05f20c91d0634585630e81117e1bc845f06fd339e09081191f89339608c8f8697ab2f5427f4ce38e0a1bec3514b1b96362c4a670cb511ed9337e1a291a499b704440ca4cd987fe2bca66acefd0d163c02669c0d10049333e66780e701d223da667c93101ca23f2666cccd1dfe158477e4ccd8ace15b47b045bf9b2608c408385be87371af41cd4ccb81160652664c135098d0f961fe83e4998f091c1259026998b03540884b51848e092c80c45bf979609a42c585be87cb0f945a84cb58ae200dc65a4cc18e1e1c0c3524cbfa8a224da4c1c7f704650fae1f58cbf07ce260a65fc3eb161a0ff45854cbd8c2a4f7a1cdc5d5073513062608186996f1af42644be985b22fa41cf4cb3848e08ec7c44cb183ca3c221f5cb0315f60fac5804133826e04cc0124cafa9a24f92462c8c5018132b621a8eb899570d845f94c6f847e31ba652c05d00b20652650c5632295327e9bf841c9937007c07c4667a4fa18b424c8666993311b408480f896e32dc464c8fbf08863e5264cc42b085a3e7a5b8cb711f95325e33b86a29923093c9154c8b849a52620e3c397072a175426340858ada071a02fc08500bd321e04292a091e30214478430d810a0c325f7c08517dd31ce042951a8187021406144bd810a12f2633c0852539318e0429166846f021411b4117810a045a62cc08528d131560428d3e98a30214a8c4c4d810a545261ec08529ed30e60429132985b0214a9148bd810a37c2446c08523b521760428c9a8fef02149344715810a4b6a06bc08501ad1c4604288bc8e1b021493d4701810a468a105c0850415172e04291f48a3302144464517810a45ba28ac0852325144e042915e873f021438a4195810a0652043c1250d62021a163c2c7151e11e454542c7890652ca0a2c8cf0d49038e39a84970fed021604280e307660ec466d40e3810a37a41df8cbe810b217404293150e0205143868c2d0d42172c66a8c390a2e37b4344821d073e038c2898515058e13f228bcc3910ba021498a8701028a1c3461686a10e22186466a85130a32145c3048e210d1230a661494ac8a2f30e442e8085262a1c040a2870d185a1a8438886190a26145c9654c3990ba3284616c5d101092d2e10d913690bb360465883b91b310eae10d892c875315442a485c2831f161c3c64085873e038c679818f010a30b4645434383e64dc2042d1fb06860e7c07183a9273602121d4d2b90d060d0c0c785cb0e021c3464c86a306da31cc1d4935d268e318c61c94728753063c64c8343190e32443108c5886870cc495c8331031e1c0428985170e1a322c8f383430d51063e0c783312572) (ReplayFast.packedGroup 6 0xc04226821b042608643da85c50b6e0c042d886150c2e20ac5df924d17860b6c33b8d5700c209a42ea8d4c8b8b20aca8e8cdd190615dc02791590b8a4854009858b0dee21841348405031639841cb46f7a42a1714a3c91e71aba51d40c586f7226d320e22691e703f621825e1d03d090e39aa5dfc335177e53fc0c68974977f2f0c5df49758b6216dc30a8617043620ac84194ff031a15542d88617043620ac33a94ff277a25d42ea8183196d25d633a80ed277a12cc446490d95a625d464147b58b7a086410990791a8a21840fd87b52962086c10c85bd20724d5c1fc94208f6b41e410985bd043221840fd8c770b721ed242bc90d10ae24423dac7dd002224ec3da508989120872841c55d10b23144234507d87da2c4283cc5bd0432084c10d8377249a351443081fb20f252c4226507ba66e072283cc7b528ea0fe4187413d803604f283ac25523ad2d060498d0894a72d041448a5288cb15046ed432788ca340a030c061064d273e39c89ce84db2924531826d146d41ce39d9176a0e32504661505f8dca141a82bc39f1b7322f43004d0fa422343c1c244c1898206522cac3d9015224ea193d37f064e36e42ca8268a0a717fc8294e9392160fe453b4dc1a846370476383491d2537061ab834b216d338667081f31b81414e055820ca07324541468908952f1a2c64a4a7594ea123423d8a96827b006409e8ca48d9b004436650378cfe0992806d40322c53f6e0f881eb1fb5401e2ba85c0993f327c99c4fff9f8e2b5254ed24d06ed194e02094fa8c9b019c0d08a9c8a73194c29c864c9c17382c9084ff389a64bf460c882302d6206491b4dc183e23b1a528c28714a12b4e142828904f62b4a3dacdc10f693fc60838bca99f7329449d46279276006c3134ad585c24af4a7f41db8d321a4c0ed4a4595aa0a145224c27977633ea235d17505c211a423585972579076e28c8c4d184d04360fd81db249a0774086951e99f733ec53d4a4584e229123dac7b51cb92b5656a827b14693fb606a82349b0f0fec1fb8936986f23241e94bd9954a100c48a4ba197b2138c6c3443ba62a426a211d131174210ec2114ba1a2622e8461b4b7b96f6167c5bc4fe78dca152a434c5070a9721a41c5c38b0a953c861fd944892ef25dc23e897e90f321e41fc83df129121e643c89508a97152c85f83b91e413f7630c9177282d3f66a4594849edf109c2208f6e96e314a45b885049fab00f40ad8155190d3f4e23b8c34912f225c5004fcb87c22faa7e3c4991be93f067e0847d08ee2e4a7e0cb9d09122e2a7dfcc431f653ee622090fc9f6f406c7b88435204d3ed624c94fe9f530fdc1f08b0a9f3f40241d6901699f3403c2189018887333e421c439d87660e727ccd1951eb13e5e065803321e53e5637d917c82bb235484d415782ba055c0ca4f9187e252d27c7c3d52ac217dc63e4f89826a132a7c3cbcb1cd53df635e84c69a330b6c06a92c48cc715143314a2f843a0a3c10e80d984fa28ba06ac0d501b122ae455828d11412dc635e839e885f34645b88447085d3bce39a872f0cc91ade39a86b69ca339447794cfb850e28d24bac28512e90e961d28cfb075a0efc7c8495d92ba4e8a7bdc56724ce07221c9c5d507252ed66fe855511a913062608bb49ebf17541cc4a51977609c45284f599fee119c77a4f3d8e561a8a79dcaed051228da4f4cafd01ca27a279cc507083a131a795c3f9183d3c963349409189917562e985d4961b2324ab0441b8962106a497cb0d07f60f844974b0d92720f8c58648dd91ba0fe41fb891285ff2f842b382fe9e3f53048534df1964e0f7c5864c619be231841448ae88ee30a143b8496b977625ac78bc28d280d25ae4b58a6c8d431b6c3504f05985a347a781d2dd072d2a1637d8f7d0ab62a1237dc03b0df52a16781800b206d0f761f983dd150939462d18e5117553bce7288a6a9d7f1bc491a4d3b9a762012753d4171d1b103c1cf4a5394a62d02743c67704553a168bf864925d5104ea55828f08253a062a785470b8539be1448bae92bb11dc4ae4e6da16e3f0c2249124807300d401c46fb806600dc76c46a18e0a1bec350410988de11a408488d6993b154464e4a47948e09dc5304e6ba7320a2413d8b36989f313c50c85a3135d398646483d89ac33584a5b4e518b4216745364e278332039c27894549c47099433d86609c4300548fe4e1da86e00c477c4e19a36642da5f4c73317d132560fa8c948f7313543dc416989b205a26f1c36b1bc535f61a28d7c9863100c6184bf188922fc235acad70d691c8638f872098571cbc6154e1380764bba594c3ef16510c861b583208b9712c42a38399003e152420f4541839e172a205c5410815384638f92488daf1c5c36b4e0d83ee54d2115d3fd0455382e8b5924c9887160c6214de99bd213b450b4e09a5ca37a45004e07851e255267cc38b10d110e67038cf90871381e85a90bb088e3e5a6fbcdf315e60a145344df385020a2451c483384ce4ff44194d459bee37ca222cd450382098a217c42f088a42ca702c393072a153c700c01903bd37ee549828d14c537de144828f174d37ce534828d154937c66308a34919b4ff44664def850e2e4a6f6cc5108d921c6140931a81b303640ca43178b621ccc18b88709bd71ccc3514de989de13cc611464f8c9e11b268cd1191a32487c5b84bb581ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d2e0d4892a8787404c8858f43078643da1bac37506fe015c9044ecf9d9e5112793ca2b051a287a08ac1eb0229283e2748a0e9d9f1a34347910e885b10b47674f21851a271278ecee31eb610d47a54d9989e6366218fc31f08d1257e24d895e870f38bc1c38eae98130fec1f18c089cff46e4908820c825f3dbc81084291ef10236097808c868f39fc1a38b029d87126c4c587a297bf01545ef40a9a2d649340544c0792fa0f9c4b4497392e60fec1f18c0692e7266c1f089729d4300c401b8ef492c335444b04e9b9eda403c21a901899333abc80790cb036e43e233cc67919313a5e0ac81530e01130622d8459098118d631a8468933326641fb83f91339029e05383d89cff39fc49c83ff164d39fe20083fd126d0b6616c822e865305f48b6405f80be0ca2298c53102f653fa09ec13d03bd0cde19b8e7e9d1b3e4c7d883511c8937062448fd29b33137c61f4cf38de2491a623cd991b49123e247821c92c344e41fd83f712c12ee6049899e942726c40498914931705f4a7148b38a523a320aac1550d99225e45983f717710f564c58a13112d02a61ea83d30152525260dc457083925be679896e82b737040ad8c1b069a0d647474c1b82b6429c1a78eb4830f0a840c381948fcb1f944294a23921629e42018a7692e30ffc1fe891292df3c844b783e112e126664cc83fb188d1c86390871b0e4a3122300c601073d029e0538c1a86a717a42f38a22868f24b42018b0082b70d541a383531d2d05560ad815503293a2e58183fb1259326e0098c9a8c0315043004a03a13a0e8c79142e985d20bbc85042a1832a0a847f641659406276c47e816513e9395e4e484df161d27ee35c89fa85ab395c16a8e8a8653126c24b83289d2b314475e4e9189de13b44d94e8b9ff2400250ac4ed09de135c50a4e57a05a40747fd4e5399460e62216cec31d2210b474d44d3962e134c5874e0789ce2c5a6d2cda5151d225e4c588969bdb29cc033895a942f167c3064a1389ae13bc50948a582621312420ca1709b2284a25fd0011d36079c821442b914a210206dc0db097d0b56221842b2041052616a81489bab024c05a4dd3806a3bd2402c7050e161c3c4024d87a5ba0b8482948ef9b0e23ba6dece2503ee3bf26dac289051e2e1a692d1d51d320f047144d1183e207dc8144d079466517451c4cffa43a529c84c83452189132e35e84ca8bbf229c2ef821c99b333fc6838f1d1e4d30f64d1809312112f0e27889ac966702649674417882e375472a441786660d2c72b439381a231520b3c67526f9018620b80610e72059c1c984971786126c39c821b105608645998c608727105c03087390726304c10c886126fe2f0a609c2191ac12f0e19894e922ee362461e8d4a96e318bc5a3498f88aa2f2a1c9c54b1b121ce41bf852b0725105e030841702ce16f410c898f05b6003473582fb2079263e2a585b10d2e18544c785b7058a086c41582c316e1263e48682db168e2f2c08386aa882f086c10c890510c20b6c12c896b0472353403087390c2a152c26682ab05860b147cc898f102a3a840e28d950a1a1e5432087bd14da26c452e8417012651aa59ac3b321f610cc7d949d587623cfc2198ede920b2f0c81c4061920a2cd403089d50e66304a625ccd912552936526827114712cd610c890c90e34c6c43882711669304e5a38bcb0cee4dfc08581070d521a8c6c9829f185a17cc692849e979f47743344bbf8db62fba2f7c21b105617bc2f88d109673055c2834b339b7a186258cc0690352481c3354975851209ec599490580c22754431c21b105636f466146ab8e66086c4158be918a9148e482890880c327542de806116320864486821913aa185410d882b00c21a5c5f48975058a2efc52982190d56366c161941b1672086c901852310c624225dfc9d50c2a018410d882b0d2e16c42db82c50e660e7c35e84fd0a952c669bf849e8fe30efc74a408981120e6222fc3f507e224421c9c7d30a96426c8bb83931d4e12e43f8808908bd1fc630c837900be1fc24eac167043212849bf886090c7275452a469190c61a424c7ce6328ea0ec48e08dd292eb11cc0b34859842649320b3c16720e2059c1bf8219042621846b081fb179e370235fc37f02cf21642de85b70b62059c8ac801112ea0c5a225cb4712190c5e0b3806110b216f42db91590082005439c821b105608648b6817b1796243418b855506264f420b3c16710b216c42de8061042608649269163066a19dca018c6104a24c0a0b3c8590b6216f40308739043218548b6852d23a205ec0be817f179640f419a8c131cd61afc19681670022006400d87a3089603d4698840f0a2e2c6235fc73922da05fc2d885b7043620ac33a8db50d7d25d610981de8d7f1ce48b6817f02fa05ec30a85b70b7a086c4158675131e25d435f85d50f4653e242ccbbf26ae018439c8bbf22da05ec2968219042621840fd844d179e16e442c8c9104c521669268c4a8d7f1afc2ae88591bd92efe10c821310c207ec5df8d4d1f820a2465b4dfb951611f45494d5d8fba00540614d4d9bf60a241478b92996f122423b8a9a9907314420c4815989a20525dfd421177e339a5e1c2891c0d2efe1dc8d0894a33f9411f9000945f28bc124823f1ca528be745823b1cc91ed600a93d08def294451745c580220cb2030c7b50432084c10d85c50b6e) (ReplayFast.packedGroup 6 0x426c22682bb0aea085458a80d729c61a4c084811107b23e3c2c485f7004609769fe82650c5e1572011c0bf017a1c4c0ca87010bee162466d8cc50046305410b844a82231a64349821b001e044412e82d7031a003448682c50cae294c4ae8f87191a17742128df884bb175482b411185b630b42ea8db881af15d410d85c7193a0b3412e937b0b824fe47308c7d072e035c2c5831f001e0654088839f206e1b7c64742158aea426c2a5821b03fa0b7410a92dd0042035c0458469032a144c166886127f2483438690368a27003c0fe802105ba15d434986990a2e3a9c10385fd022218bc13242bb84224c540a8844d0576144c5a48d591853085c4304b49962a4c548e292f910c21bf40fd82651b3e3532289c2bb162a054428991c525f221844b586fd150b093c132451384360aec64e93152136152c8f68151089a144c3ddc99123d1144e15d931502a21134286868d043630a410d82bb262a426c64e854b23da2c540a8821b0b8e0cc4226850d0d1a3e641248ced090207943dd8cb085774c5484d854b02a202fc05e94e30fda558404582bb0a264c5466081950e02538c58a844d0a9633c454285071f322d44627873705862d247c44c4fa9c630ec5a482c6950b1fb459894e3262a1134286868d0e56348c61d8cc51f322a140f282c68a274c5484d854b02a21fb4ab0808b198202fc05e8513189e1cac05e80bf02a24c5484d854b0fda55840458cc10a26313c39b94e3089a4d2407682c7089a0a246894d41a1420efc79f4ceda22643ec7a38e4f2151313e3f68b31198230ec6168cda8577086c1c4828505122d3c93782b90576141a5a4c1e51962413c3ddc3bf2075054610d83731d02420c2e3869d262a34fc05f8211162a085c34f868323e24e5c0a880bd0b363e642a5909b0a1a31f46fe840f07320e5c12483d90bc21c4c38886fb1f2a1e3c8a6908b0fc63a7c66d8f5504b208843dd82ab189e2d2442f8a6317222dcc31081e507e64122627cf8103ca01346768d408f77086c63087bb051228ec627925b1341422e10b908306e6141c24f82c325d62432841c21b06e6171c34f86970d3a47c405e908307b250ac3898c5f058a3d7c2588c2b093e4bac10b890ca1074c5410d83731d0247c46ad48158a2e20527aac25718b9112e225896a8ee3086c3b88b509b4b1fb49fc446b858603d2234c46b249e11a201cc6fb00712d369018df28f771eec5764b4996922d345a1828914b12d3614489a696930a2454a4b43969a2b723ddcfd91f0245f40f287ba932b51645ad43e796b6495493243e58436265413b83e707ca2d0a1f3c21b04ee51941f38b48913b453444e43af875e3d525e1cbc31b49035e06b88d6a0fb13dc97d4ed382f21322763c4a71d8d27fe26e944b13fd37662f494668b2316448d3433f867e0d5c6ec433fa1c60cfc76950799d72443c1a290d4a0df0d14794504388b6340a81fc58303ad40e634e8c1f993a4a521efcbed07be307a4b6c6a712da19a2216c8f106590b5621681f105a940b690d8a62985330a49db4ced99da0efc86c843121c909be27f854a8327064c13f826f166d313e1f98a3a93e30eb4875459f989e26944f8859f13dd105e20b9439049228bc11d834b20dd154e20e82568a9b154c2a685c2a0533e040f28fd8a04307944584245848a423c81982411fa134fe69f91bea03b39340fa8f76a00315e41824ffba8324f7a640c54519013fe635c93b899672bd49018b2697bb201423849ed93de0fdc4f643c999660f225edca7717b62f7263dc24b18f533fe0f2903e89734ebc1248cfe811712e40454fa98e620834829941c87773ea47918f6107763d727d4cfa921860ef48944fa987820efc85e4df19be240bc2b490309be3159c2b1856120652d3e7d48df087cf0f9c5a74f919f22534a5bdce5116f52f6e2d1859f17b53f9653c85dd14f91b2630286c89fa7068c0d089509f1328cc8e38a3881e73f540794a9d962a2a72059c17101653de61d88e389e973f341df8ee6915337d445449839dea3d241268ede85b30b644c14c179846137460b4f21838e131278fcb0920fa24c26fdcf5d1c6a07d477d4d3b85624e7265bc8330e0a3e2231ac8050c6a34ea623ccb71bf52f0e6238bc3154d3b2e27994549cbf15040f14e098cae18a2367c7170d9d37a67a58af28faf35fc9a184ca8a031f5c2804beb9c124b946f4496992d225ec1f18bea92d30f7c1fc89689c0f3c8410e4d279a4e2c442768b2a9a4f1384703432f865e0dda59dc1ed2029280e39a849b0d5127ae1448b3a873b27ac69381f3073a280a6cccd991d6a07cc72c4d9983ee07c480a4d2793d607cc78f4d119a223b2c0f98e5e9a37126c981431b863639824efc9e109a2277a269c5671a3616aa215c42b09a506de8678eb3202606dc8834c1d89a2139c60e4c3f89c2135c2768c3e9083231c4204417882e4762650c1ed1941225ea5f88968faf13a46cc467d819e1f5a211c47308450c7e33e831e8e43146c39041678e6a059a669c1c319a533c6266854a8b7f18bc2df429b83360a6a1cdc1c107352e862468cf0908319dc69345018a022e8442044d389a62c4233fc22d0cfe09a42fe8454863b0c740534f6f87f251027adc11d024239120c3c5ff0156061a247d089091d393e01a8e4e99431a2c650467b8aa219eca014267a58e099a402c6fd1009)) (q (ReplayFast.packedGroup 6 0x53b49198f6301f615142a385cb1e9e20dc78880cb02be104479783db1eae0dbc71b802d03e243cc5a282591e16328c3668f0303c50f6e2088f2f008248b47a283b51eba53b491985590b9620dc7888f4f0a8a0cc47b180fb08e6109c2288c6906fa0f6c785825923f110467a283b51eba1564a76922d1ec6010407d92330b963d3c41b815f1e22032c310854706ca0d8471b8f57005a109c4f884110952394a4f8c56d262e200241bc24f22c1114622784511e9e20dc75e40fb8472090c07d8f1093ab09446c941058ada0414410499384b2078a4b8c50719ea33f2153d387054d04163ca88390f2e09343108105198115662ac83b91b0915664f88f44863b0bbc2ac401d803a0c72384c4e118390a8638482a0864f05ec19343eb8e5e0faa05dc059017500e617c8038918b06947e9467f804601f20e1c1c30cfd230e2018ff283b715d40ed46278c4e458a2dfc5750b7d22ae1df8b3491430efc4ea431d80220c72150c63705410c9e0c58326895b12647ff4077895a01dc97943eb8d7250f21d5cb0115f60fac1f683aa87bf0f7c1fb8fca91371c7c38c8be4867f0cfc83c487b918621ec6b68d7290f736c4801486b843601c444b43499c960d247204867805a00dc72242f3886a0bca42accff1ff9206e40d90150aca3fda40dc5670ae6429a408c97114451fee775914f1fa11efe01f807a8f5b107412d88828f5308ec441479b892e53fa3b8ce2f20de3d12368c5f310b919b665f83e907fe2c2a300c18502fa058202dc73120a6016c7d44559837e3432288c7330d49143e37e87050e16206a23ece870ab107be0f7879b1d45101e2038af905922712203c2c505860adc4f3422b92f6471c4a541e99f4210d486a4137a162431c21a8f9c826b1bcc912412d9a8a0fdc20940f7849e231206ac25b0a21027e01981e905fd00960e080d504be332c012408d9f3207cc46c407980f24f844d0407981ca5032038c21700e101ce081885480e302fc0388073011a4dec430896b025a073c09b807901ee0a3c04f8db504222afc573924d247e165c3d6822b0cda2e74081877103323f3a07bc28900f1027e05e8071025a524c24983d880f301cc03880bd017e0234096813705a2073c03c896b0436104c430937b0a1e29b438f8211045a3c9c573924d0a8a153c2cb831b0456298404f923f0f52202c3368a6508fa19bc08192f31b3a101c35686b10d6618045378a6705921cbc09a80f713463514266887a8cdb219c408450f83460a3410d808d08261c9c05e812d039e01e44b58861042208b47938ae70a8a0c6c543923f236a1f1c16741378a1e04dc52e828d14a9143e2878137855625aa096c08d12d60aac09b812d0a1f0a241478b66825b04dc1478137025a023473782110436023420986d1157e17a44b5850f0e8e13cc3b8450f90c24dfc5ce850f0436104c38c896b10d61efc58f866d04ca088497f877185862792368c289026d182e2768746826f02344b582ab025a04dc5568a5d042229b410d84130e32068c16787c710c24dfc54d850f12d63c9c2f48b1f0cda09941108b43058626c209bc08d10c225ac096937f0436104c1468a6514de143c337821105563c9c52a85e90bba1ac438f8b1f109221ac305868b0da101e603c88aa825b023407cc2c512d5023604681c1038601e44508b471135023607c82c30119045e8058ef9075a4092046c08d01f20b1403980710ff6141a046c54b00e6023401180f913261f7207cc08d017e01cc03880bd121a045c012877101f204b401189410a961a9c2bc91e1121a348c1658137179d1dc6011808d23c22504486807300e202fc05e81171a46084433b86a70ff6342c1588506811b02fc03980710ff602f4011847306d20dbc24c8ced0a9613344868117004a020407c8677042202bc47f8cf10a0e04fc158808d0836342c5f383d90ee2344c28647718ee22d345764d139fb2336412484629a171bcc6c9940299e31b9479e4ced86de01cc03887fb058a0b0c434422d845a19ea06bc0d7071133161c18b29235638425abc73716ad33063108d0a991347844a08f0485174b8c43c828b10ad231606881c3118a05648a84c7f8d9a24ea627c571005a09240f881ca85e700ac12681f505e50f1e88f8d71270a0f1c9954be18aee2e061b183049693008c1b5807c92bb159c0fa8d39068a31fa470c6771e79220e78a800b211d1f9e30a80a681fb008c07e474d88ae382a0ebc5830fce1d0c3a687991076075c0e5827317c120d6652951690370e7c5f7929b110520269bf924d11111b7e56f812b15e109b613682811bdd09b610e828d15d9064e0c9826c8db31b7c36c865b117a17023f0ce471fb2079c7c0470180fa01822e2c56d20f5162618083030a8a1712289c57718b511a68218194865f15c4124934503950ca612689c8864b1a3c346903085770bbc6444215842a0aea190c64d17010c6610d807c85bb0e0c59442db905205c492f42d78e321774a8642bb892a0c643f0832907b104a604d915b02521d7a0b6c66f0d5e102497988091016206c41a816d246d085618c86ff0e161254973415182a21c947f7415195461c7c5524111865e0dfa011c11100460dac7628321064a01ec01e821b29c215d41d49397042e4f444864111804608446f14109a076238482040d784360a24937402382a24c5405f80bd0a96) (ReplayFast.packedGroup 6 0x224a2fed155002a329a0b6c1fd004217f2032c06502d905260328148917301948b242d380ca0b4a21bc065086d22de03293fa907b0194957478780ca1e1a3c2c0650f0905de03281768e9701943a5474f80ca1d3a37cc0650df11b8637086db073d2006669883288cb0dbca76420b841611922aec57517da1572206c361247101965fd8065077e2fe2032c801180a10340329155117200fc41e88b69173103498f8c030232019241ec11b18052006206922d18090bf61a6856505f910365fd8bf9081a0f045ff417f86c205fa206c8bb17f210341df8c04881b10345fa80fb075a2fda206c3bf180a0f045ff883d116e109c20688010f322ff4410923118e2019241ed33f0ba230040048c0317fa0cc41b08d391a8622e2234c4b508d1116660e8cf124021164259839e8fab15bc5e98f850faa14f441e4d6d892e1cd461d4d6987ee36826afc06914461d8c0914d5d921a03244b541099a1604226acc2bd043d34de2ba869d0b812cf61448b7c878b086c1448b3c81e303c43324231845e0f14118449d893a1062698c559221934b606390f89a570ee41d08f369a3f352c55d8dc906052aee6a580091b7d1e26345878910192ac6383840f0f4525c64b88854944b2aec5128285056e2ac255dcabb05122892288c3a90ce21442631c36706da16541b9806085830e0416042f785ee280243ac71910e9307e6318c688eaf4e140248756980f307c30a80f1983e1cb4078477d86621df46034d13a042411a685cd0b076634361df904e9a173c341d88f0898fb06140458c7d0aaa3982682c9710ba221566c6885496772cec0f281f320992cee59d8fd69a0734140f281f320a925c64b88d03077e341681781ed1fbd340e77e81ed1dd925c60f281f31e160efc82a400d801a25c2287c00d0a1d1b4600686d0804b00340124cff801a3a5a02fc00d00bd1b6600686d8991300346444835801a20d240ac00d102933f60068d5c885b00342164cfb801a410a079c00d01e533d60068dda830f00340c344c1801a130209ec00d027933c60068e9482ab00340aa48b3801a22ca59cc00d16710e4e0068392977f00345df4c83801a320a193c00d064d1196006846483b700340ed4ced801a34c266dc00d1fd9335e0068fd4999700347af4157801a055a65fc00d1a05175600685d4997700347534ca5801a3c125cbc00d172d321e0068cda98ef00346964c73801a33f2634c00d1a3d319e0068d2a98c700346524c59801a321a478c00d11e10c36006830c97df00345f74c55801a31ca061c00d018512f600684bc98a700346334c51801a318a11bc00d046d31360068c589873003462a4c1d801a31425f6c00d18992f6e0068c38917b003469b47db801a1f6a446c00d11792176006888c9023003442e47f7801a1fda38ac00d0e291c4600687108a33003428c4517801a145a1cfc00d073d065600681948da7152c045909a8d93081ca5d4685801a3412234c00d08d1167e1098b148a17142c15e8d608a172fb44088d6114f629e453e8bdb0e42142c2cf8daf1c36208c4128847054a295c16886b1261a1b4c34286c897db085c6b04be5801a50246284bcf8476091c7c54bc5848e3e6a5dac2490ff5288e0d092269023288c408891108022a8a5d8d24d292a558206bc21b01ad2e767ad9420836f442c0db868b220d2dee5bd8e5114bd2d2e5a588968d57003430a86aa969b00347924b35887a10fc3fd45958be64b742ca40f1801a03c258fc339266526062bb858d06c6170a4bec20712751df63be8bed08022ec23bec3ef07d22f12059c19b029e1df43bf87750eca02cc09148ed9de614ca409c621086a031c9b34713972a17745c8470f930217744be4325864a23b20f7c58303dd0f761ee94808e071a2c3fd41e78f2a20e4660418d805a079c1ac82fe801b0634006417f860a1524993400d82fe0c0c006418d8e0606346c44703801a00fc6af418d801a4cf40bfc00d0e261c0c0bf836306ca35a20bfc713001a1c0c58f817f06da35a20bfcb1f02fe0634387881308de0df463b8d5e963f00341b88d8900e236ca0bfc703001a05fc8b6836d0e2618641b78d5e9617086c03085bd00f92bee992815f0d9900360068afb19ae0ecc6f24afb801a0efc65d4a9b8c5a4c9a4f8d35f19f5219e2c7900c906f115c653480f847e4c62402c055274e01c4904464f900a193a2b4c2c909f9114622b841b003e203a208c25905c101d6038807486933a34a3b8e8d06ae0d220c7c2eb031d0f6e926893b06f100ae4338f6d00563962153c5e9040504162c083410b55002e06583b921a2032c1dc800b245a3ec40b9910122aa00fc08d8eb48017032c1dc83c10ab2443c0828fb100820a9c03183db220e48cca7685cb06c2405487c9101084e10443c787950ff220e400544118ad20ee46cc908c87b70ee4868400b82be518c0058e0f2302314a153d0d11d6a0d94a76410587720f042ac83db08220a9c08290148823441c87c8eb50b964d2a1edc3b9078215641ed811b21a2441c88090f906c2172c18043db8772046c153c00921a20d8488040cb9dfa15647a283b51eba032c7a780fb8b961f7400980151769032e0658ee701f63d8c8aa803f023238da07dc0cb1dce00dc7a283b51eba15b412682a7086a12a441087970f2a1dbc41c91791d5a521a065cf45076a3d742ac8041245a))) (q (q (ReplayFast.packedGroup 6 0x2ab4279821b027e284c536871d122a49cc3e6878127ae2a4a0a8c1ef02a2138c1538915042e21d2153ca2b02a22ab42718b33136107be0a884e3041e21d20a8c2b309c626c454984e511022aa447c8915239a20bc3e7815124ca29b20a8c4e31362067c54984e514ba220455488f9122a4734414884f0eca208c8da882f0a362f6409281510902083c51580990cbe0a9c9878c1914460b4c2b081ee91f32a4c52e84e31362085c8568a6c9103138c4d8821914da2a4c85682b314b9138e1648aad11022aa42718217041e24546178a2a89c723e41648aad14da471c2718a929237139c55b4881843624541648aad0432220453648f991f2086c1fb8aa891f30fe448a4875955a26c443a84f1152521d65368add0f9a1e040ce8281043a2a4c0739221055629723efc91300d229e219fc33f2a4a28d2261c401144a0264261930e8f9728544ff8a0685532b7494482a88f4f035c4b747478a9e175426545c98bba21d2234c1fd1275116e12582491eed0bf62b282fc829f40ec026909082933c5c9604087a88e021c0a4845b0f9a1f1c3c091b5029e052c911809302d6246c153894488b70b3c93884688293116c0a4828d1435052638e82cf0f921f2c423884f0e8e05244db445b851a28620a4c7470fbe23e2043d44708b6021c4f388fb13ca278c04c83fb0e2e1e9a043c087175a2e7c4ab810307f60522043c5c912a62e445d58b6501261c5c32080868b9326142e4894295830a044f243e794660f9c50e4abd8e6a325a520c9751482295255cc23f1ddd239e67788e71f3a11048634a898c2a15724f4c9e9007600cc78d49e99ba63fda443cdd10d9a332237dc07f0592221a339c5450aa219cc4b645f5a86e00dc70e40318df63bc40188f6a8be317d42f885f31c02505a4e7c071238526765f2841e930b1c642ee8eca90d721ac4ac491d8b023dea470c05500e9079e0f38cb49167014403a40078f62453412d81ed0302001c81f481184a218bc5e986688f3715c4124868d1a8e313a3bec2490d164ea203dc68b0fa901d603a807a8bb700ec5e642fd869a176c95582fc8e4718348ae8dd48e432f2c4864333866627a2387c66527b61fea2c8c5cb1511162600d951681e3163c0e081db01e113160a981590329130e8ae8a2288d31c8c38e8c488293024c2e48149024a2da222dcabf123a2af456089b915721c7c04992e8867f01b4a9341618772032a077c0ef02c102b62e8933f001a0cc4189830315760c0419f80150a8e15246b591f3083e116c056846929d217cc70f881088d335443cd83eb08d2130c32083f507e6266a261c3f50e1d11a61fa8468815b00548f9845b083e004c1988b4b072e1e6c1f580ad0efa4b843208c0908d30fcc4ce40ad802a107ca7489cf015a130c295846889873b4c925445d898613121e5c6ff0a650e8e470896a86af0e7c14f8c38865b266438785dd1e550cae4c28aa709da2a3a0b9ce611e41003699f83610b120d5c39083030022004c180800906561514196845d02e600342f994e9102105ce7a890fb074643bc1e588b2801b16240b983570e420d84004911d267e446c2e88ec129da3ef480f95490f2e1d747a8832b0606009c8338083167202bc04a813f001a184c5ea85ff0b212ce64b090fa8e4316241ab872116723d441db90fa96730d8400447218b120d5c1b08009222d16261b084570b110d5e1b0835700120cac180854506060044196845708ba485c0098f3f075a439ca0a83cb0e4222cc6398b388e4343dc1e08f3e879b117c749435786c205cc180830300120caca76933f0ba244bc2a2855f0022004c90b832d08ba115c1ab872118660f341dc83b51e991c861dc8ef6879b31c4390860907723d4c77095490f221d142d4853b0b8a34ac36383cb079a22cc59c4c7187723d3a619cc3303ea1c82619c30b00150d5e1b08009267e174418180110602151419684570616002c1ab8721877238c2293c7210a4d1ea612791ba8b9709243d444b59a3e352c55d83030602172c25a80150a924f9a5f8cc3303ca3fa47fb901917e23db2619d03520763dfc5f890508f5f3b7c7c983bf1f651be63d786f8983b4fbc22248a784721994453807f0ff5301634985d50ab92fa62978dc31c791ed687a9105086a3eb20eec2c303ba1aae10c896a8b6f0db403041dd8c2a185c10d882b0b6216dc3da8be90586084c60281dd0c2a086c4158be90c2e31547f886aa980b08641099403121927ae4f58d9a8f6b086c2de807d0b6e185c38286770ce21a4c10c8213121a36ec03091590ca61ed2601c67712192386470890c9803040c9e3412982060684034812897ff160c3c443e991e63142094c3e902512ff620e937f231d14f60f68fe08667039c07489c683a722c442a8b3b03e60ccc68940538d1200dc1268cb526e21e5429e883903a50146028805302a9290613b8a4097f7504c6194bf9997e21b2076c0ed0c5a4ef20eec1dd0c4e355a5fbc6a319c62fd633b8dba976b0cc4610466d84762d1231ac5550c6914be1238bb4875719b41d54085847614bc042451f94722fd41648a3f09ce147a5faca3914760fdc50e89a109d22d6448182171f11147e51d8a1d0bd2147a5e9cfe704a218bc1598235002a4552186c677061922ee2ba888d0b8515062a081de8b2f3ecc08c8eb6846f09842cb81e1003608da449c21b1056) (ReplayFast.packedGroup 6 0x1cd46524109a62a426c33f836b06e603cc8e28023043e4b7408f8397041a262c16640f380462d24710802300fa4c540848373089a152c84d80231056161c2dd8c7d0a9603cc08e87ae81e70c1c415871119ae03cc15b81b48b0f4c541b9844d0a96426c01182cd060e37f43dd83968213008c98a896f12c20dac96e8b15021223740f28f98844706140be8c5880e7161c51d8073050229aa039c22300e60af44d7422384462a442c38a3b15460a045358647054a296a323c6470bef1ac486b458784462a4415b82c3055629ac4d785db14b5088e55582c5044629ac1408a3a84470afc5554073854a296c15b8a3b057e2aac2c38913033603942fb822308e6126c24b87df15222a64278807323a5088e15f82b70bee28ec07282a514b62aac0d985871226066c5d984cd04464acc52782210cee23a410782650b1e500a2fbca3b01ca04fc45345878b0e085c5354587952217dc5518587051a03e22fbc6e90bee26ba374c48303460b245559197279117de14090ad14760aac52d45878e6a0a0451d82c3135e2a440d885330b0e0aac27a8a5b1556176e09282a88b0f0b1428244af824e024c9858e170ef21ba440c84ae8677500469c910c83b3004400c81d911990aee05c87650f09074e1988d4b00fa00c62fb8d4b0662086c01881d310d635dc2c38683067622c447f89e90a96236484d808d001e0e54a0b8ce917de12c40e48d790f1e09246a085db0576160484846d9900a2cea2fbcd4b066247c20e9c1d3042e1b620e9c3311a9600c48f89397017e02f40b3873524a6426c65d808b0cee321a018cd4b0662532c9cb95610bee17ec364870b042e1b643418be7182a4a9c486825904ba00c42af88b103a607243c78791229a1d1446c8109009a160c2d383f31aee053c1df8f288db30cec19884a30436152c46c909b0db216747428b5c8db3023407c45878662129c19d45538aea40e436c88a488cb0feca1d433da49a16520ebcca70aa5041601e807519fe21f2028d033020a01443df850c80a301443fd803700aa416402b90e5008a0044421810508ca431c29791110b0e53ec8968985067a075c1a193652311119617c850c80a301448958465218e0ef47b2446588ca210e08288430cfe44b2421d03303e6143498a89b6820b041481941ed83da03e23d6c1f301f10416286807106620dbc9288371224e23ac872912d130a07cc082883b10861d0c8a6879918161fec40290592312315c026844f0f5a44724dbc8eb13631a9c07c49ab83e600b469c82ff0f1e09f4a1749858ada527248ace3d08923992420d4ed062600341088217267e0c0418185d10a8a151c2a48011002a077c48a884112d60c0c00a83010a921744004933f062600343418d6d23e63262420c25727a20aac64f92eb09461cd442049459b32316ca3a49158436526c485cf9127420f7247cc4990d4d1f2ea2587ca918724ec9ba8a9c914b1a746bf8d3690eb36f40f981f11c6d032e0658f608ed7034496c471d9c523de48cf45c989e628f229ecac51ba9135e80b8ef50782404a261c5cb23d508f611e82490a7913062c0856710e906b64e48ae1035a2c5a195c19b035b024c2e440ef91860b2446184cd035a0cac26b876b01de13b448b8131035e13044fc8a7d00fa0bec1fa80691d1d13060d78d95071f126c5d940ef8ed6135c461832b035a13346a68a95035e2ecc24d8a73092e2a2c39a8a630e3a243c098882b025209dc53f8a4925522a442ee84c3050217fc0558a3709820654452810b071e03ba3b5c76b0655135e47c8a9509ae2a8247cc4ed09ba2a3246fc28701f106b619584cd118606b446f855701f1237e266885b0d06237c2768d4c91bf133442d8cae9187230c74889a709e62a52461cd97118613bc54788c309be13bc546952d118613bc5318281058a28da461cd97099a26b44d384d71356230ca7e82c500fe01e44d389a505f61cbc92988b511ea0fd47c948c39b2e26b426680f910b60a344d148b586260faa44dc403116a05c460c47218e4225aa3f8cd251c6a1fc476646c38f460442284cecf01f106ae0d581a912a911ee2848f2e800f08fc003431b8d86175a11bc477180104a623d812883771bf411b418f8376063a01cc545063500c601c803090ab16f433f46318af24faa26cc18b10a9007600d801c864f18c419341d783da075a032c4d900c91f5e46f87d68d0b06a4461431b8aa20c6a260c4c10d0921560bd8cfa833b0674441844910a90b6616c826106ad14f611f824b1ed106760ce81f30a79220e44181f303da3d9a441cf7503ca3e0a11ec7fb047a220a440c05123dd21d60f993811815197e1f889ec89c705ec0c58cda854f172c55c8f00833b362c818415194f23f9448589a51136225451040f981f2054415b821c82a3054454980e9114e0af407c4151857e03e653680f909c629b40a88aa509f626c40ce82a701f22aa439382cf0f9a1e0432f8915147a13bc549465f82a22a9427d89b1152630ac07384ef16aa2a7a271c1a3155a0a9c55484e305a7177416944e3955a13b454944818bba13b4169cebf28cd0a9e07c8aa9054e0fcc53d42a781f22aa40a88aa507f60f8448a8a870362273a0f7cfbd0c123eea07cca6d01f226c410d8915034e054455284fb155a1c7416787c9108e1ce40d78e9f24962a4c54f84cd16a60b0c9ed40f981f2)) (q (ReplayFast.packedGroup 6 0x14143e3881f092e0af4167942c8a330b0c2824517921201a452f4515a122429c0e9891c88cb0f8c94341ed8d4e07b20a4c465029107b6767910103da412a117d33911a608ba280c24704763e3227cc36114e511ee68883b710e910e688790f9086a3ec218dcd7119be20ec1f188da83d3084c2e881e908720c6c71644399da2058475a431b83e6084c2e881e9001a0c6c75283b91d390c6e10985d103d2180c2b3803303921e443a28d7106620c4c10d80ad0b02169c0068cf683d300343018875199a032c0f48e251c7238ac2c0831b1c7648b489792431c5d0c6e1248c7483d3032c66681e902323b5c9168cd50fa637ac07c41e9805a0034301895d03d23ccc23d878901f2160c3998bf71e0d07a6006922d02323b6a085c1e9219502ae35385bb0b6a1fb443680ab0636463a055c0ab187645fc39b890c815710e443686a70b762cc43f680ab121a1cdc10b86a5190620ac46784b10bad02ae21c886d0d4e16d43f686770192500c0858107083602ac088431b887221b46cf810f0ffa3074324831a88ab3cec142828114c5088e39b86a50ce230ec0388223035a0b8c5fc444ba19a420487a9105209608fc5a24421931a177c85584411f250f9699f916c87ab01b4039407980fe01e21c2cfeb047e409a13bc385138a09dc4e14385850209c44e9425d9c0e0a1c56041179e52434c1d690c88043045c01041c59a122e741dc8ce6804300846bf81c50042401a0edc477091226220ecc019002601d20e2c6170c2a2fb401085750cc2045e01082c5180d008601085bd06261a4c01085bd0cfe086c41585750d3218542d885150426157458585b304a2189a078c0e701d2272a010c021038a0af410b882b01e2458c3498699064615d415f82b70de619a45a681ad03b6170c316878327fe17842ba86690c5a0c8c03f859b01e62fac28381171fb601cc16391af1ad229320e2c0f1038a0b1448641c58042087c0e293b501e218ec4868a531cd627ac15585f714810716010821f0aea32f42e1858d2ac20c8c4bc86930dc2008c078859b0de60b0c1f28945283601cc1a98bc3271627aa078c693004203c42da85751022500a08bcebb1c9103c62ba8c5b168e09442ba8c5b0b862d1c34c88bb0b7e1aec37940218d2615d407881170042316c22a8268822f05b41038b70815702ac3d1402181e216d408b83230d2607640798021038a09948bf80bb040e1b0a0e2c575102100862ba88110d3203c42ba869303fa00842da851903b2045c191840506c628247e380f3042209940648207194a05ec0ed86bd29c608e416185010a0625bc16392931ae9045e0fe80210d261a642ba8c050baa081c12e40f181e615d434981fd00421a742da851904221a6410783850176081c28b8bed180a1af43d180f10472545c00d85b506462b5421080110aea166c649912f14a639ac1ea844b022e34240f88073148e148c0e28719013602c43c784f90f4a2144672444b9cba3b2473c8e3287ab04846ba83d5085238c47608e772396396a1eace43074239321c2c69d041e15d40fe802110220f541c28e0908950f56829869d03fa00842da821102fa08240ed8255058607f401085b50aea145c35e86930a320c8ca71850307a91a7634c83230aea19fc65e8c5b11760ea410886db041a414c0be866904aa538c4ac8b9c8b67018410988668a3319540b6851887ab0f544b78faf1d66046c87f45698ada371a2a9cbdd0941131e0c2817d1792131a27cc5e7235a1cfa191c4f90d3a171c27c83230b1e1eaa27cc89d114a154c27c85688aa72274452905e89f322742a985b30f8220ac34e84f90d81229e25888d7003e0e52452c8a506da426a452c7c110560dcc1b3836d0aea2274295855318fa16cc1098cf500c122761b6854a90d7323c71148439d1e04647c947c184360db42a9854a8d83372c360414f829e42a2308c5e90e3e18420a7d4751d1e3fdc81d906b005a096c11d889d029d0b86170859318591c0633b9162861b0cc43808213061a48542bb951d1276006419e8d5a861b1c041099163043620ac18647bb86620c623d5c0fd062601823c3c21b105623cc28b470186620abe10d933d0e010ab699e854a828f1e1c161866b12f606b41568b6d14020abc0498b11171e1bbc3e68781024a25ec0d380e5028d0abe0d68b8f0cd60ab45b6897b14021bbc3e68781058a2a0461142ad835a1e1c15687ab055e308a3d5c97b171e19ac8d88a00855b0ab43c3c1ad171e0a0458847858932531a0d6c2bd035916165db88532a1906b615b82bf035a2c5c1428a94835b06b44e48285134d06b633582bf0332161449882a50359161614282710cd6243c5248199054a083c52c8809144a0b440928a8b0bd2026408187850f0e1eac3e085850f760a62335c66b16261f7e14280728cd701cc14482b717210b6e0d483ff0cd60b6c5d047bf813a05da3ddc1cf04422d1a0dfc1b9037e3fa23bccf4919d63bd22efcb35131901e62ef80790ff510b602b842c879b0f3410d8f908e1f1b1c387427b84f6249a388c27b15b11ba613d8ada8d83185c5444687a49a074a323cded00da01a44874587a42a458c399822d112630b221dc73702890cde21d83371d1110ee19c835120ed04260f986870afe4dc2079c023060e19fc1b5837301e64714011821f25ba042402a86c908760e5c1ca82cd0d82) (q (ReplayFast.packedGroup 6 0x41d433292772642373433c91e881b300fc34184731d9e15dc9068213021a311a01fc03f01f1027e1c184ae807f48b423980410d4e1fb4598858f29f60d8c256803f00bb017402c84c50d9900fe6528735058d0006002801f01c20004239803f013e413482886891361027e06c809f0d1200fc23980e11361027e01f847301c23b3c01f901901b2027c0c68eb8813f00fc06c90191e92027c1a08d9121a903de353850881b30384886803f221e40542b8804120ca3d142e794010f1e0f04883815f28c64214311818f001503562b09016807f09542d68579008211cc03f8c0d0df6062464d8dc50c9e0b1a000c01f000a03840208001007e036482690511fae15e498f900104aa10344568e690662385481a823b01a90366a7680d9245a406206cc03f06c2038402080d9221e43442bc82550cce22b487c866d2109036601f836f066203644d58eb881b300fc1b0836f008215e412a8667115a03647578e830cda3a7206cc579008200fc45682550b060cc401680d901ee09cc7bd40f7805a160c966914d0f1e4eb206cc58301ab226464a850f04ca036201fc0e1008244048259011220a400412a85ad115a43d4840823b04b62d142a190cd0f660d948ab8ea31d61000600f80010007093c3b540018c76007c00280e1000216b42618003037e421481a8fe91e1e41fc2b1868b0b0600cc1778621065e1e240e5878f0f1a1764843400381c216b411f80f70d1600fc10e8b4700063c2401980d529d903de80a904d1e8a43e412d8f96807f08fc345821d168e3f5c001c23f0829000600f800501c2000480a8fd71fd203dc3a040018472038401f800100663c247878f4504b6000c3ce903e807f15c411c80e103961e443a2803f210a40d465080f7866253b201fc23901c253b401f80d58ae2072c3c787b10c760cc407b80d503da0d84083904d18de43e2083ce15152d03de1b2836f089500fe020803e81c315dc91780e104aa093c98a80f720963ac488290812022313c12d878f229a01345c090cc81ef4c5407b8be1020d03567348e831cb203547574107824239a47418e9d1cb238bc12d8033009a483c9b740f7a62a048475c40e18aee48bc01080e10426083c6d2820d03161c82070c021245e4c54915859b0082038410d821701ee09ac03984c307ce28e2070c07f03ba3562002c00501c2007a080c4c500fd03869ab86d91b3100fe069846a800b007c002803f11c2007c00293151675001600281fd1b3200845a880e103e235d2070cf6d0232396206dc6eb2219001600f8005262a025459d4005803e0014a3a40c582364042002cd990aee24ec00880051739025601f88e0803f007c82d4083807a01d2025c25300fd007e85480831d1e012c00f8ff71e364cb43d2878f246208e4082408381063c6a042c6f90405020e7fb802d003e15b499687a50f1e07c40e4404b9fee3e4c01b801f0ada091c8be878f0f4a4cb478d401f9e36036c855801f181a152a00fcff70b9e020c06d90ab0042429c0f994010f1e1e940fc81fd0f2e1d7401982931f26152c37280e10096025484d80af0132021483589d504a24cbc00f81070596103c0ab811d27aa428c8eb83cf17dd02166bd82950226068408c82ba8097038406d90ab1fee020c01090a703e650047c9854b0dca091c2e7878f0f4a07e40fe8793108a1e543de87b100660a4c09f814102860b2c128906b018a0a5c080804b04b6042413c903b0b321452025d06b03fa00848538ff703e6021411390a10a7e186c312850713ee0114025814f22fe059c6bf81e2829f323484d404b813a41ac7fb80852142173c2b68d7b20760804025843704c60c9c13241019f2641ac0628ff7048e008485381f302021a0c34790a31afe042404282272142186c42180e709b22b9c1318b368213096c81d8ae702323a3a080d0a71fee07cc148851504b2096c9b0903a81c3036c8558ff70106008485381f328023e4c2a586e5099a091c2e7878f0f4a07e4019821704320adc51f807312061ac42f4860723be026445b887302121d9c51140db81b641ac0708f930782324485240db81063fdc01985cf0ada06e4121862322fa472c3c7879903fa1ec406d82e921421e2c18e8c6f0a8615ec02289932075036e7fb824301c23e4c1e090a502be040406991cb03fa0a54110829302ee052c0cb909b0962036c46a841b0a0a13fc2a8917f0dc645b45ed958108a2053a0bbc0330486472c31185cf0efe213c0bb86c7266a426a0bbc56d22fa1e5441c85690c961a2c30841019fee00cc2b683c1214a472c04185cf08c6426c25885050d8e0afc28c856881c33fdc12691cb010604040a1814110421e5441c8797006606e46bd80e101ce044c0bb885f0ab614e429f82990e921efc3e141778202039c7fb856d0b9e00cc12691cb10421e5441c863b1af605dc2b486510bd21c7c30f861d1a6a22e20bbcff7049a472c089810101c2050c0a088210f1e1ec40198d7b02ee026404e81ff037a40ec2ee82eb21222164249888a82ef05dc3e192ff04fa0602080cff70b9e020c12691cb006615b423181010ad2146415e82bf056e274228cc603106104067fb8293049a472c41083c1214a020c2b6846300661e5c3b791792142426c25880990f1e1ec406f863b1af61b1c365851910fe41ac062829503021edc08081a108424f6c3a5874f09fa) (ReplayFast.packedGroup 6 0x9ea051c7370fda02ac61d8ced002a088a02dc05b17f9017e0ce9029193a017c043d37f083a4b148f9405f8dee095c02dc2ab193d011610c8063008a51d4109885922c6060402d80cd1825016e10c804500c651d41098086808b0114031805b0056087c0309163249a017c043c52b13e21854010893b0022163c015867d16a20cfc12b82c3055606ec09e84bb10b9017e19a80cd1ac1016e03182f9007e4cfc5ce4045805620ac02285770426171c74088cf267e021a022c2130b8e01142ba8d6d0abe00ac02d85c700c6017c34b8677066a40f202fd2dd0b8e35b403985170e4e0ea400f93030c8e14ac02f8cf901462f1c19c8b1f148629c202fccbf0c56082462840458b8616342e38735111a15ec0158c5b03fa411400f91530042055c6b6862b0c8e33e45e381751a1900ae0c480af008a031410882170056063c00f805f021211341a78a7503f640f2084c02b018a018c10b8211008a02bc0c4818f00be007c10d8073099a171c2cd945708e606dc8e18817032e0424ab0889118a2124c1c086ad096e2f2c0df8a1f13462ef453441bf8e4e06fc2f4899f14521ee451341bf97f627aa084c21b031201cc022859b0422085c2f08da1021106de1a98bfb14ee28a45418a6906721f945ad405f803e086c2e380630042515c30981b12742538c3f189f100be3fec628862b179640f473583390145063e057802b018a018c10d80450a9a3a042e380210422515c4c0857729aa233cab0818f10824c0a0c7c5c705f200fca6a8981173a1a7c62894fb15ee0054259899c8313001417c80c503e23e620c0c00505f2018c6eb40cf85f2152a057c02b055a0116067881b003e0314108802b015e06041a8818914423d64432875310de0114685806f0fa22ec42f68a708313033c062818103ea3d620c0c8d9019f00ac06781811e8a44341d690eb01f6002487c4181818a062480b8567015e2194869800d2206046c0c041898ac2060408c80c4822f018c1ac8189001a045c07d8aba8313101407d800921e9060601582f9007e03140578f6d10ca3e84249800d1efe3eb41ac886e819f031417c8005005600fc05780cf0302404c7d78865219e046c00690fe83030be400280ee819f03bc88340c5818a00ac00f929f018a007c01580051c5e03bc75980cf00123aba067c0fb1d6e0eb475440c5a33a0be484d802b23e2085c10880cf018a0be44f4802310363e6468592850f2a1e4441c874505f2152c01188d91f4e113444087af048e05dc52f828d292105de17c854b11021ebc8f8840f0046236410d807305f600c406c859d297a11445f7850d0a72079c2ee90fa819f0be401591f10422008c1ce8b3b018b01540ef8bb126ed028e865843121a901be869924d209d00ae0388331015e084405180cf05f20014062802b1f6639142b6886f230a3dfc024924d1f4100ae06280cf05f2001403880a300560844198821b015e06044c08361249a06240bb87970eaa01bc023811b2095062603882110302493406783610436260406282f9000a028c01583311d6a3ac4734868f05fd060606280cf05f20014038833102323adc7178e9d0ada50043c88745075a0f047548eb301f63abc0c08eb90042455475a80130b0216ac3418189031b01c406093a101420e546158dca8313085c4b582c320bd06060388eb728021e5441c856d043601cc12684350bba521a0bbc1c906763332062c0cf00e2028c01590171dea39647b681770ea20eb41e09009202603ec80782ef018e03148018049037a3f8a062cf6d1cb20034062417780e2396417c8005066202bc03780490236400c1b09010819f028c108801f00e20cc47cc80cf0f5e4934645837902ab008428640a380e20844a2b81770a96033c1ed80a302a9033e03880cf003e0cc40578f99233e21bc685417785f200020abc2f9237a15ac2b280212219053e6798524828715442c7938e81e303c417b4141a8b21832089c5dd175d0426514899514d1041e06c850a81ef3bfc0fa8f6081eb40747e640d98b3a168407c40cf9a7e008447f40cd8d6e19dc043c0212605020616482530cc9017603482da807f53b400f4001803e0014000803f2002017432980f680bb0c142a2804101760204a3186cd00fe328c02e4081808205641618c5280bb11f40f0403f803e0004002803f00ba48b4040824f06c2010416182b705560b14a1a86cd01ea328c06680cf01b2021c02087dd038e15142a392dd0732099c0f14087808203d406780cd19460d840e780df099a0c242838547093614a42958495072e3f7496e88bd010d036602080f5019a328c366943506c20dbc0e080d903821f7428385050a8a14ac3ed8cb7040a078a06cc1b71b561f2a040c05d06c2020406c40e1880e024c49540d980821dac2d6807f25b2326c636922b02b2033438a80d90942216c29986fd1066478a06cd2eb08e21bf438282051cbd02063b5922d06c20dbc24d8041245616b40e08ce3110e5414261842b036d00fe00f80050002017401f836501b100fe00f8005000200fc040857904aa2044840803f0b5a43d402e837d1d624404808802d047620743c787b10822150a040c01f000a000407b805d80ba00fc917901106e23ac401685770082545c49d8c850cee07f488188010ada02040e490610f1e173c0ea40d9900a0df201fc03f0d0611cc02080d904aa))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec0408037003d00a604080011eda001400f8007008a3964014821300a6180c26b8f9f00de03ec41d900f05de031c7f181bd0092011c01f4081800e0efc016406f9ae20e4401fd003249a3f5a01bce5906b20202016d017006e00b401b806f00ae007c2cd821b06de4c7c5ef803f1fea2d447df904e806f01bc02b8005003e159c10d8603066200fc7d98037019e3adc98f8bdf22222ffc82740cf80ae01bc00f859b00c600346b5402d9d6e00b402b80050ace180c9d687910e8a0e44067904e80df015c00285670c06440c0038213008a00cc75b8359275a2574037879081ab166c347917101f1033e80b860310b225748694081801a404202bc2f900ae055417c804504263664030868710b2033c00340578c76011400380570102366407c83bf1fe9033e2b98603211a0efc3c8910d18f2434a037c8e300dd020602b863b00eb1f4c6f5405785f20114109800700c20cf402b83bf21da152c7028d55049212c45e087fe80af084c17c804500c2493400383bf2621011610d8cd100ae01d40229315003e084c58a885501021a3407c81e51a15015e022931510aa015c2264081808a4c540aa4075808a4c547cc405786e6304a029c56701a901363998d82808b1eec1098603000e013417c946f08ce0efc24281f3250a1e443a28044809b001400f87d30ba245c407c934d1d9d01166b8839100dd00ee1df8006805f24248e38910800f001c02982f91dea27a42b9828f050e072c3cb87d900763d0402280ef1e8600bc0ec80fd279e3d1c84d804b1142235c45384511bfa38842e99560809700f4459402f80a6001c77a857305f227a4147828703961e5c3ec803b1e821e3c3d8914d04fa1a0c71781191dbe012c7a293cf1d463c2401783791536493479f85431e1e094c107896a8097014c0038ef50ae60be44f4828f050e072c3cb87d900763d040778f43008a1e3c8a6827d0d060c8c5e380d315f63ca40268f09009632740ae404b95f616540ee909b19463782022c053000e3bd42b982f913d20a3c14381cb0f2e1f6401d8f411c260cc40778f43008a033c4408ede808b014c0038ef50ae60be44f4828f050e072c3cb87d900763d040778f431c260cc43418e2f279a171c02284a6807712442448e12805f0c8c7a28007050e014c77a8e2f02323b7c2b982f913d20a3c0e5878f0f621d0c13e86830946113c9958f2917e63cfc2a18f0f0102012a003c05302423d0400383231e8a15940178ef503e6015c0678edf007a00ec03a40cf85f209d412387950ffe426c41c833102ee01f202bc3231e8a3bd40f98053007601d400a803d1dbe091c2198c6b1e7e20dc794403b80a60be44f48ef51e8a006c02a805703a6055c11c8247254e3b7a003c02f02423d0407e8f45005e04847a08ef500a63d242b7803b049220340f98c6b0f1e1e54794883906d207045f984571e12001c20e8f0e805f04847a0805305f238bc0178ef50ae604640f88edf022a3d149e680cf181a32447a481811e1e130c3ea862306222f1c78484510e99033e0678052822b3bd40f880530ae63d041918f490492313c3ca8839036e1a7c08a8f0f0382306c79483391ac6110c0df8f4283833d2402982f91e7e2f1c3ac41bf80a60be4324909a822b0c8c7a48c4f0f2a20e4029857305f232e44078443178e3d0c57d84591e520454784815f0d9a25f20dbcef503e203e2090c1211c5e047476f81b71e92014c17c89e91dea00f401088051e8a3c241a682fd2922109411c93211e7d06de02982f9087a04740908edf1c5e3bd44f48249100a3c2465882fd0ffe0cc433f8f4480a7014c7a08001023a3b7a0bfc001037e3b7a029c05302fe48b478d417f9e363b7c029931f038d014e77a8f49000a3c6c2b8817f1e7e014c917836d1dbe260c65a878f0f2a1fe441c881280a73c6c7a281cf00a608e43b5898280a73d147a481c11e36014c0ea8edf0b0206dc01f41cf9e9207043bc805300023b7a0bfcf491e36073c7a281c103c2014c76f817f1e5216040ea41e1847216b44c141d59e923d140e08005279e134a0e7cf1b245e3b7c98a81c7823238ba0e0c005066200fc76f8cb50f1e1fe412685710f2a20e44098f3f0382073c22b81c6839f32d43ca8839049a15c420e8f0f26c64c620e3c59b038e3c6a0e0c59b000a0cc401f8edf196a1e3c3fc8f1b049a15c43ca883910263cfc0dc84471e8603ec79a8f4705da17340e081c78ba21dc20e0ccab08ae3c2420e858324c23c3a029cf49000a014c7a081c7086a3cfc0e08f46838f0014750859b03023d2400280531e8213e478d41c1800a3c6c750881d0f1e159c0dc84471e8603ec79a82ed0b9a071c7948cab1e12160c0e08c42838f20743c78567037216049d481c18c7a1e320dfcf1b023238bc98f811d1e8106de1b08f28833b024c232419794ae29f45a189a4831f024c12e4189800a03e20c0cf291e8a3bd43be8f4882eb2fbca9e41579c2a0d0a09cc45d02724d0c24b8ca6827b095c11e8a34825f024c4e341098ae22612062c429084e1fea057c12f1f6d028e2978fd880bf39b459a88d080b70674814805f0146016c062867f015e04240f28e67089238fa084c9151ca902be06280af097d03160f881eb1c0502be48a80ab83ca39c2051d37f083a2d1a02dd02900b6017c8148257047a2b4c051849b0e221ba45f88403042e) (ReplayFast.packedGroup 6 0x6447e41978032243a0c6c01912fd060600c894a82ff006418741778032254a0b9c0191271059e00c891082bb00644b241578032248a0aac01911ed050600c89168273006449f4131803223ea096c0191335046e00c892081af00644a640c180322542052c01912a9028e00c895680af006449a40398032253a018c019105500ae25a862b1575008e30481608033086c01582170032015c198811b28bd006606080390146008ca2b86130422015c015896b121a035c6ae872107a219dc01880a501522ec4ab080190dfe1c1c79c8cca814b008c40b40a38182028c0988139014a231c09680310281029602b80a482832c34ab0865d17cd04e602b80d7005504c602b802b01ae0294463812d0b7600c4586412d842208b2052c02b043627ac1fb83c5256d00e606082c50071028e02b802b043604b201cc96b059204e403f84730e56015c015821b1bee243406b845507ee19dc9fe8131014a00e405484e10baa0bc4351836706da2b5c31492dd2a0a19ec32480a3196504e6395890d0cee1a9401086a882370a247c840c98a0e3442060c02328ae015c6b0903d18c20324114822105860b140608289032d03065bb89d716fa08945af40a1a6d6072a02ccdb51b01015e01193a1042e015c015821b08260f846da80a080af015c0d880230e6a084406094570c26016405d8c6713e234cc2a2854f10221112043c3491489015e0438057010e30a410d8073042e00ac098867707c2028601193a11b01021e011949b010e06c439a83e50046526c043802301824ed410d8e810142426a043c0232936086c08d934f042e086c011949b193a00844308d4d010e1f8416a8c911b9d04c6011945704d1046e01181b129c64be437e821728ae09a443040aba936008408d80ab1cc9046e0f894a2822f01cc51f890313420cac51840bf817e35b2074c1db12ed027620983fb1209014e77183b91f89009e71983b91d91005e2bc915506260c8c009809d002e141c282849b0a5219945cb82b7004e014c0c68fdd043d014e2bc8c8f1b961f5c0c1844510c1009e103886b10c1005e18980170936046a00bc09d06260cc48aa8027002e004c1918579001a0be427e8d8f02361a0c34a869b093217f43a380e90472195c43182b9182a014c2bd8c370f4e05fc69883431f3d03a6189811b093217f434d809d1b1e13f48aa801700260c8c2bc931d001a11cc91682f90cd24e443798bed0996505c08f8117102e03a447780050a3d03a61e4812113320ee40b0832d0bba03a44168edb12ba3b5a090c5010f41014e1cb88c900a5046e1618664813b455400b80130af24c740068313245a027408d86011b52048409c84990bfa0504098888502e5050661f8709182d04e62bc93431b96154a090c579245a4c7404e811b035e0b0c476411ba2aa005c00a8013001a0c4c2bc8beb0f9653f409c93431b9635fc1cb84c71efa0f640bc83ca813b02746ee83b91f92046476641178e663f7203ec02300f90456380886681fb1ccc8b891e104262fd207bcb7707f2251a067c27f050603e2063c33720da41a41a28e7c817b02f43ef8b02817f00840b340bd856e2de405e89ef0cd60b141558be30bb62daa05ec2bd05862de41408b02813b3b9408c8e3481030d8496e407181ee38e202bd3b500ad01bea4f83b905e9015e01580230436242a026c7af08921432018c02309263192011c02300e2015c040804d013a00c40378735130d01be038924100dd0276011807100ae490402680859ac22af481e404d809a0206038929e80af015c011808d00e2532c0ec9241017e02f404080570056008c10d806f079a0f7434a869b0aae125c55883d717de10b42ea85fb03a63054630408180ae01c4920804d12f201be0158071043635841f9841280af01c499440539b6e2fba026c0710046086c46c8f9903e63e440154047834e050201fc03f06320b0c10c896b008b16f4838403f86320b0c10c803f0f3e25aa01fc319005a086c005885704320dcc161803f198625aa01fc6c91a0900de5a5800a805b00b494f802d262a1ce430c86c90fa60dbc29a817b04d2013410c8860805b002c10c873904360c64016803706e6126c30c86c91a0a36041f18904806f54e439c91d1063200b410c821b060e426c1ca800f282e3f740e684b1102a16f48ff803390da3532016c73922ee318c1b5853502fa3dca014c213153a161a005c00b09ae015c00280ef0016015c0008faf008a0464759400b805a0114014800b000e008402b801f00023ecc72287fb075a3e9407d933f1f563eb421386210f3500b60148f6d00020be47cc4029808a002c0148eb7202e015c00f933f0236440a014c007077e002c00f933f01be2e72005c029221a40542b69065000e011402b80331d6a007c0028001039203bc7d8878f0ab2002c88382eb009203ec69681bc805300a402b80010052001c02b800500a642343c88745003e01140168603006e20b44ae8fa1001a38347d64037800e00b41e0860300a600a402b8005211a0eb43c887450f1e1e9400f8033008a00dc2e2803f265a37fc16886b102323aa475980fb1d5e0bbc06381bd013a002419883910b5214dc2be857f0e2e021201fc045023239d201bc007005a0f040148057000a166c029908d0f221d1400f80450c0614ec2e785a91cea418c198895d022d00a62cd80450052)) (q (ReplayFast.packedGroup 6 0x519a0b6c09f044e338a0adc09f18a20e8a076c2ed03a1027e01082bf0db605d432a8659032202dc0b6815b02ea1cac36d809f11e208fc6f38d0f0421027e0b6815b01da05d404f837d112e2e720b6c1750caa196434a81830dc1056e1108bbf044205d404f865b0e561b6c616816d06fe056c438416d842245540088ca520a5027e372809f263e152a04fc0210cb2195404f86e51bce196c4b6867323c20b240b6807f269a108c1d7416d844634a465394f1002a4e5c1c69155262505969468072825300ec00240ed8cb64e4a04fc6db0e56027c32d81ad185a064a05bc6e51b99027e0d686550cb20b24395821b02da224c33580b7099a059404f818113b62dfc1f7819b0ebe1fbc184830b01da2dcc0948b8b092e14c2076c6550cb2224c33581ad013e060410d8b7f02da0b244ed80b7099a0fbc0cd875f0fde2ca41c0830906161b6c07693b909be2e320cdc1ad033a06020b2c6590caa086c05b81ad02da224c3358a250592506c1ef814702ca13a46ec81b101320f044b141658caa1964449866b028e1c9405b84cd035a05b4512865b04360b240c08da716fe30c45948ca907020c2c7fc80ed1a4201745b940b7835a195432c816d112619ac512821b02ca02dc1ef814716b208aa05bc165035a195432c816d112619ac512821b013e06045bf819b01320fbc13880b705361d7c09281270fde2d845c68b2909ea0b02138c1ad013e06040498164813f0a0404f4165835a195432c88930cd6086c16481b113b627d40b281a70e4e0b3c40187cd0fe60eb4594409f835a196c57682c91392027c58881750bd619aa0bac6550cb2224c3c381d0813f196c16489c9035a027c58784f502ea2bb433586ef0f9a1d9c10183fb1baa01a4a7e8afc82eb196c164807f0406272436d86550cb2224c5f7802d1681027e0d6865b15da080c16489c90caa1964254817511261e1c70f8e57013e2c220bac65b0592272409381ad15da080c33586ef0f9a1e0498586db035a196c26694fd04e208840ba41ad843206b219acbb903c906760cd819c865f002c10841bb8e1606ea028c0511da90cb61a283c680570cc401543278342357a156c3311575070e0e182ac863b0fdc48d431b83e61df218cc51119b90c461a28756861f0fbc66242bb80661b42032c71700c9094e15d803304a5028646c801f06a20282184ca25230e2dfa183c2e506ad0c161fd81bc85df4f04200824885ab0b8c0ac81b484e32bf4335820316122c9457642658b960e12126c87702d62c12112c52f1352092c7b54139849a0a04138813883232fbc0c1c16d042103b633a8fb5044a12640c19505099203b2069c3730b6d029e03f82490e1d020e1f081c680834b741c4403d801603ca019c00b0066387c839879f008100ce10c80a7006654e40414033814e1e7c0058033009e3dcc10c817d0a6a0102019c5f3003a1e7c05385b901a60dac50580210c2e096401e8191043200ca0c8c99105de2352019cced0065034e6428060814f318c8398e1f01071e7c00580419a8a0fe4133403d807a0b5439d87390dfa1e7c2f9801d0106010430b80a706fa216413240a786c2029c069819084cb1e7c4308265049e25aa020c5f3003a0c1201ec5f3003a00f4020830580c2084c1ed42d58be6186406582d5007a010435f42d58f3e17cc30c801d0b72321410c80cb01061afc0278f7305aa062c068826310c10bfe84d8c8d0a950906050871d07723a62065d22f0a96012c109806103ba31fa050c71d0766467a038c071077201c417f80170dca48b42bc931d225e02b4006933f019602841db9128819701c400b86e50af24c741db8ecc814302c405083b721bd02860fa8d7d07c21d5a038c2ff002e2f4c9168579263a44bc006933f199a032c7748f311ec238e40388f130482368c05040cba67e333400b86e5245a15e498e912f015a00341da80cb00463cb471a8dfb06350bfe00b86e505fe3bec1da8efe85ff0ee400b86e5076e40aa17ec323069107be0f78faa822f0fd41f981728033006408b409d8032027207bc01901ed00be00c802e829300640a442f78032145a018c0311ef9038600c80e085eb006419f41ad803206b2178c0310875051e00c8146835700640d54151803205420a2c031028902b600c80ac85df00c431a42ed80620fa2174c01907550b6e00c8d58851700641454133806204ca115c01904550b5601887e685a3006446242bb80323c7a15cc0191bd10ab60189036853300644b4429780320dd214ac0191edd0a4e00c8972852300641a3416580320592141c01912c1029e01880a684fb0064745427b803223ba13cc01908bd09d600c8c4a84e7006461e426b8032215a074c01901d1099e00c890484bb00644b7425b803224ba12cc0191c41095600c887884a7006458d424d8032345a124c019199d090e00c8bd6847f00c4178422d80621af2114c01911b9089e0188ad6844b00c435a42238062233a110c0311195087e00c943a843700c44644217803246ba108c019043d06d600c81b4840700644984201803224a20ffc019127907ee00c892a83f3006449641ed803224ca0f3c019126d079600c890083c7006447a41e1803224220edc0191285075600c8906839f006448c41cb803224920e4c019123d071e00c8948838300644cb41bf8032256a0dec019128d06de00c89668363) (ReplayFast.packedGroup 6 0x18642f8949a8027004c10c800f0016218c6c083e304cd00a6005800f0026218c145400f801e00a4157403fa67a0182014c0d3062e00b410c8080801f167c009800f0b7200fc1b68028807f003c2dc82131185003e0078213029a24eca8e933a801f00dc010933d0026032c12b800f0a56152a007c7392496003c045885d04c2307a009c17500fa004c99e803f00c1004e0ba80370e7201f40b68fdd0be2004c1818060807f008430a821302ea00dc10c8739007e381449d83eb00360b2c16c813a82eb05d400587d3030605b42f8949b04d6280c355418382ea1f4c35587330baa05a20bac5bd0d5500fe0ee803f02db002c66186190e761ce4145403f807e17c484f949b0016377c135416983b20e5a040c855010105560aa83ba8053008410980610b1e458c1cd885d00520984065825682bb13a429e4151879a002a0a6c733042603f48b1867700421a92012c1b50049038604f80e0826b0b2401b8db7057504860c7821e822b08e443e4107822a0af415f8869022a048415f8106824308641414107820e53ec00a800b0b8e53542898677168e0adc183410786260af400582f9000a01cc08a8d2f020e053208ac2b7022a4dfc10c81b30e7a04840c2818b1796098c13485c70e0a18cc63b820f057a0afc1528235002a4e5ca4d81510606074a090c1b3022a346410c82bd057e0a940908b471b26336c1d48abc824301f42e3949b01f20a1c00c4115843206cc39e815d0e620adc08a825f024204d40c2920b053a352415085490c5e081c2a08abd002245640e98c26826b06cc10c82b7022a097c090826102ba1cc439e8195041602ec383854506ae0afc00a915903a604d461341218752163c90580bb0329045610c820f024204542e3412182b601f415f82bd056e0574398821902da074c05e816902423f9443a81750bba27ca0bac0930bba06da0b4c169025f04bc0fc416d854a0afc15e820f056e086439e815b062608f44fe8bbb003105a668e8875146905760d9873d056e45fc087868102ba0a7c31b8c11030e20220aed17f021e1a041cf820b0b260a74444415b857a0adc03f415583ee1fc2064cbeb019105365f58507220d031e11d80c682970fec322815c8273045c1f983f50c8a04b2032c7170cde08dc03281692a26201c302869081c3541411386a0812f53f403f8d210936025c35b8a030d4e04e413b8671013e024c47285051dc63b641d2842509623b8204bc49b012e141404f8c032605025e39a849b22da05ec2dd84f5121a357433b93911a35024604b89c501c22bd404881fb07de038a078c07f1dc9025e04b82c915f1025e0fd80e115ea02441f7809b14664a3c3b388530bce1c64506409181c22bd40fd83fb15d625ac0a58091042a126c4af8aef15da348403f84771f590246078840705722bcc27380e115ea17740a7863b03f61bb42b1859b184a20a43b2882710161dd42d785e50bc61bd4392814b117e2304519806722924a3c047809102e2025c0a688f915dd053623c81232332114a078c0e101e1052e57480e115ea052c2d08a32829707ec57480e115ea00f457c871902961fac4279309155e07ec03492dd06162bb4243835c829707ec574806901c22bd401e8af90e3220a497a8af30296038457a81fb007a2be42ee87350e4618344e2884d20fa1fa45768473277d03860fd814d01c22ba20a6c1fb00662bac1f1800a8297052c57a8af115f213742ee871903f60fec96491cf10e617a43e285c9138a2abc158927f0dbd052e0fd8af515e22bac16e87ef1092052c16b8af8829707ec5788af515d60b743f788230a3a2bcc3fa876909f606744e240f183f6024c09f8af315ea1c940fd840301e22be42758d21049903c6579872503f60acc3ad8ade81db04c44f083ff07da100c4eb89d90066278a040c28b001500f619880e1010200f414180e38126001a040c2c9058a020401e89e10502272a01ec33107ea01a404f80ed01c600f499e919e81db0b141fa806906620b2404f83eb01da127494f8387060503b6003807f003e024c17d850d0f5e0ca47cc40e187ea002a040c51b066212341ff808100d201f4758408181e20384040809f0e5603b41868d1481e3020411c8df681db4eec072805d0e4a19aa070c2c908e6038407689d702620ffc07889e32a06268c414884f0eca209c3f4806b0b42520c05a83bf06bd03c607082c901da275c09883ff283611cc04f872b042626e404c89a300d602e43b288290a42133437386b913bd03b607082c908e6027ca2e9203099a317c076865e81c30b24040828113c102061628081059211cc04f872b057e03c407089cb0296053426686e70d722c8426d8b1082970a440a582e8829b0b1404082c901c2272c1598ae3024a28e423982bf01e2079c035923a82970c348bb40e188e6020416282bf01e20b24a0d82b3013e1b1c0aa814d2a0a1334901827515be148409288250ef603840a5414d8d72056c26a8127240607ec13a8093029905562038bd102a9056e02b8bd115e103c6164809f0e56353c4e38b01099a135437386b915fd020616282bf01010386078945d1a41020607080810dba056c0b685bd0bdd05b610885ff169d020612982c900fe126404f872b0dce089c4fd94e9085e08440408b4e81c311cc68382d1013e1b1c005816d2a0a056c26685e11966001c00280e1077e))) (q (q (ReplayFast.packedGroup 6 0x44bc17c8005267e0034005803f0d8e1f740568e9b0872042c1c3810905d6012406e83ad1a7200cc3c787910ea61d0c3a2808f08160cb206ecfb322220bcc87d40ad8012001c37282c509f6216c0904031858a1cbc27a83eb0a6632042bc863102f200c2005c03f0012023416284fb06620bec005801f06020c0c99e800d0a92005415688b5083d002e03f800b015a086c17e87fa807f002427d80dd000e0afc01f818d051a060206ec219058a0fec1018287031900fe0498a05051e269a004c2c509f6126c00480dd035a086403f803f007a0fcc12487ae807f086403f8333007e06fa06ec009058a13ec03f809f07d6125c0444009858a13ec03f809f07d6125c24d808d267a0024006849d055a02f419981ee8113152c84d852b013a0bfc62685550111027666c88ab003e0ee409b408d80fa00bc6e682c509f601fc07986e50095017e052812d013a2ebc04689e500be0cac5b3408d825a023404e8baf174e06ac6128825108e2e4c158860b16cd02760468ba705922794159812d0e4a02943ad8b66811b02344f2805f16ce04b4052832b175e0b1402f8b67025a029404689e506562ebc27a809301222e4c27780eb01e1023609684fb02262ebc27b8b9309da0b0c03dc66527b644aa02fc12d014a0fec15880e313c9012e02f804b1f31017e017804b064a1a9c17c818906ca00bc025805f047208f400788a900f6182410c841d015d01ee7ba824b2061017e03d802f00960c94353805f02c240ba02fc21d00be04747bb405f84ae0d940178609043202bc06e863900be107203dc365005e012c1928df10d4e0cc481290271ee2331c81190052022087430485810b4a20fc41c8cc12036095c31c80dd06ca00bc0eb805f9bea4f42025c02f00f623ac025833100be0234017833111d60d9476781610d16182426090dc811b01ec017811d0095017e297808d0d1a1a3c02f91b321890236297808d03e61a2c85d87ff07621082046c52f013901ee297802f0d4e0cc403d808d0f5a027602f8e18811b0d9403d802f066217d4046910522020c6c866408d8a5e00bc353821d056e0d9409c81dc80f701ec08e802f0d4e03e404a888280f70474297802f0d4e0cc403d87ad23663e6a03dc02f0d4e1eb402f40639bfe0adc114405182660a8a025c7fb0e061a347e14035871a0afc281402f805e0dbc1b9808c805f00bc1b78373032a126c07c838b11b2027434582b723ae1432017c36f06e60234031804b06d2014419792dd06de007c003803506e60cc40b4849903b2426c46c840f023e08cc5f788ab005e01ec286416980c60da4028832f25ba0dbc1b980f9000e007c84d83bf02d23fd43728dca80c70dbc2a5405186de0dcc198823b0a961b1c003801f00c6012c1df87af0dca01447fa802f28f508ee003836f003e0dcc2a588d9077e012c7d9823b0a96126c15b91d718f6143211dc2bd0a0d05ce0b983e302d908d60798296846712c4646841b0aaa34f2115c589046508a60fe8036844f089c15b8b07050a29f2113cb3d14f9088e191823c838310041fe81c0844303640394139a5ba00da005c00b0271087e00583d4822f002c08b41658016059210dc00b05dd01060058040817b002c05e409d8016027200cc00b0031016e005805a8293002c0a44219801619aa0a3c00b028d03ce00580f280e7002c039421380164f02108c00b0a4d082e00582da83f7002c38941f7801636920fac00b16f507a6005829483bb002c14941d3801637020e8c00b05050716005827c8373002c13d41b780160ea20dac00b04b906c6005825a833b002c64e419b80160b320cac00b0451064e00587288323002c906418f801617020c3c00b0b8d061600589cc8307002c572417780162dba0bac00b156905ce0058b8482db002c0bb4151801605ca0a6c00b13c504d60058b1c825b002c5d5411b80162c9a086c00b174903f60058acc81ef002c09640d58016046a069c00b165d032e0058c348153002c563408b801626f2042c00b188102060058c4480eb002c5cd406f80162862030c00b175901660058ace808b002c591403f87f61eba01bc00b042100ce0dc85810ac234e44ae8d010f1d00be286824b0f5d00a600584128023359ca4d400f8a5e116c819400b84320044019800b001e3c640148011001616f402287d300e237aa014c26707c60162008c00b001e00440548037043200a478c8313015a4cf40424029801e426c03e94ed0389004603e800f00c2004499e840500161f4c03780d522e2086475583551ac10046005807d00c20c4c056933d043201d46b0400f801e00cc03e8011007e21640088595001d0046007803300fa387c008949b02a10046109800f0066004423980fd1c3e04348f34011801e00cc70f801100fa002c01483cc8023003c70f803302a2004400780331c3e01f46708135001e00cc03e808a8023003c0198e1f00fa00bc040949b19c20044045c47b00150046006800f006603ec283830325d61cb436e801118d1020600780331c3e0542017c00f043200cc70f807d005e020467083cd1aa5020600780331c3e127a017c00f043200cc70f807d0be6020405684a506261ccc6718213185a36ec0f4949b01de01a401740819c3e338413c800a805b01b40f040298016236412081f51f31004e07b83f107ea0302007c00f0432004c0148739005a) (ReplayFast.packedGroup 6 0x5452a805313460494816405783c201cc52f840100a61a0c0fa818705ee01f475a405383c201cc02b8a6f07f6177403781e1034201cc077805314d2015c53785dd0dda0fec0a785630b5e17942f1889f11460cc4956863f14c5014e039805714de07840298a550656268c02d80f880df0bdc02ec07d1d6d015e0298a5503c201cc0048a6905921c943ad89a280a7014c1598a6e80a707840d080730e32014c53480ef05ce16bc2ee88250de2211c36a405381f2015c02981e100e61cd424d907d07f609cc003405794be0ac44d18057090e298a02bc0730e32015c53480f90e6a07840398a5f08020bdc02986c5055604ec00a80e500ba0c9c07f81030e4229941708497115101760f081a102e2048c3bb87651ba9015e0f08a5f00ba0aac00a80e50562268a029c1e100e6299c531805714d21c94241807114de01bc17b86851b5a1024530805314c901be0388a6f00ae01ba038c07303c2015c534840314ce298c3928315104a1dec16282b5002a12ac4d1406f8d8e01cc0f08a690806298c3928315104e202c53384cf0906068407c85af0bba13f437a9121046e1264532405781f2015c4d1805b92be03e402d800914de01cc17b807d0bba3ada02dc1e100e610044af8a5e80af299c0048a6f0d5e01cc38c8a6303c206840938a4b05560052029c07300a6297c0f0830b00e6100c39282f700fa123497a805d104e037c3f4835b173a115c757843314c5014e52f81e108061c9458c809925ba287a011c683004501462e58a50809f070404083ff01ed013601791c48093095c11e8014808b00545dd88de80671724429887324d500ae15b8014804f0b0c00a40198022002400c4017947a177443986d6802b005c00a82bd0121005e0138017002a02440088bba804f005c00480150122004400cc66500f1005600b8289001228fc1448a37004e006400a81a7090100661018019002e004404881a302a20054004848103fd006600b8151002a00240ff82030cca4f6c2ee9110802f00641018033006e00cc00c8a25003228dc00b81a900561c9400a91a12a06123c00c81ac806700cc00c804513920b24693404589d2005a019c02b002e083c019403fa3c2008459840198032024401f802b002a471c00b4033965a024200cc03300320af410789b4807f138400b4033802e13840fe8037005617a400c8017057e00cc0ff81a50b5d00ce01580170e4a00540d491cd23420af44d040198066005c0158b59007e005c272819f00560054a9788250ef604fc00c8200807f005c27282a5002e00ac00a91c7012100ce019803f041e024400b819f00560054272952f105e1f3c596809115ba07fa01fc2bf002e067c015801509ca54bc41787cf24ca0242019c1cf143a019c015801709ca226c0e7402b8372009c04881510056026410781748057005c0138091057e034c38d8151035205943b28829062a0862013c28900e5006e017807c802f005c1528a3917760afc59587110cee079c08d82bd139600ac00a8ae30d62049401380990035009e013928e805706840f34027907a1d7a00dc20f1565005e6f98090802b0fec101801503fe00240dc4015802a087400b81b90936257c124807f0362177410a8fc508ee07b200cc2492441005e08b81f8802b0fec00a81ed037200240ff85dd002e080c34193db08ea502a00bc00903fe17743418473040613b49ed807b00ca14a402b8e9f014d00560dc83fb022e06c410a81f880231e0c0d691c502b6005c0db83230022216c0d9873d017e0024013862b083a47cc20c8cbf111a088c12b8015003613dc05d805100b60062013c01100fa005c1918fd91c8e14bc15b82f4802f00440ad820f04160adc03e8027002e0ccc10d80a0802f01f40434011a38a056c15281b30e7a083c15b80bf10b601f40048027002e0f94006802b0462004409e4031831602ec1344027819a126c08340238b460882005c0c7275d00260048dcd0dca002416291c5006209b4018800900161cbc8b6817b058a13ec03f8dcd039a0234019870b008a11b401180c501d200fc7dc8faa804701fc3da8f1d004e008c0588248808b1274a1f80fb08de013c02290890809011603f82451ade35941d083b90c12084c76e40338012002c3978dcd039a0234019849d018633f400a857706060df42308c728067002416284fb00fe02bc01891c5006500fe1fd81d2806714bc0a490890f6900c61628009238a1cbc60186a48047014c3da400b80120b1427d91c5001601fc22a850d089a239c210843d08820ee476c400b816e002604682c509f6002401f800b00660124038800d267e00c401180bd092a0112011c07f225e0f841fd8023049239347d18fcd01ea0c42022c4fb00fe0acc02682130ff601bc10e81350306061402281250d661024277807680df1914065808502ee01bc0cc816e809b01fc1fd8023049239347bb8fa301ea042499940498066002c16284fb00fe00fc0048fe707d602242868495017a052c0e2403380663f9c01982c509f601fc01f804d003d00ce00582c509f601fc0048007006200cca1f8631093a35bc24a812e8067001c16284fb00fe0234897933f001a002c01f86c7015a15e474d8439021603ac0198cad1c8900ce175804901ba34e4019878f0816023c3a940eb85d6326487d8eaf21fa18f401940ad800e0b1427d807f011a)) (q (ReplayFast.packedGroup 6 0x3cc0008377001e00843f6803f0b6a39fc6c38d230a0e00042a5401d871a09ba007c0f3007e00842dd800100221cd406680bf006e05141bb8d871a1d003600680210d060004007836709361264162823900920adc161841d006e2fac283842f25ba0a641e1400f801a03cc0108001058a012415b82c30086003c05f8868801f00040798377006e00843f685b5237239fc3d1820d1b0e00740668024801b008400a8001001e2d441d88224800315dc000818f033a4cf41b6931505f2008400680150072008c01482a50026012451782a704ca16b4058831f02fd00a6000800d12d5008e8e2896a801b15dc000819103360adc01b81c310c1000699e836d06c615dc98a802103ee003415582b7006e0004a71930302fa08340dd93570091000601b80170002008c5ce400185f20004011c2890081003699e836d0aee00840fb8363262a0be400a8039001a06d40ca92dd003a0f4c01b820b12760bc415282e516ae00d47318c55076a1642006d33d06da00fc00491c529c6257c0068037267a0db42bb802103ee538c39a80cd02fa1fdc115820c8027162c2718142801b05e462e400ba456152c006800b00fe11cc15e820b007a004c00a8df704fe0104a2e400b80fe53b4005807d002a00a40db80230eda105a014c07d0016005425c8023857a3182005c07d002a008415e8c611a76002a003c045056e099c02280230662061c10f80d9056e00dc0fe8017047210040239065000e472c80a4023808a008c016833100fa011411c82df006e00a413381fd080235d2016c2b70059008e1988187009e008c03e805700d6013c10f806d041e085c034816714220792035c04f1a8a005c245945d06620742030c20f1459015e6108ec6809f2ed407c8057006e013c06c8331030e01f40368ec6809f013c04080fd01ee026403581a901721d9441482bf0421015e107804f1a8a517400b403d8936083c01e80f90512005a01ec28d002d00e60008b50802f00e4009803d0072005c009805709062e5202bc03900ae017e0d4805d8b5e1bc418e4057802600e42418180807b120c10c40138026005e00b82c500f1004e01e8013002e019c02b8130807b004c01c802d002e019c16880a30562076c358831d02d9004e0168017007a004c02e8285004d01760a680ed00be279a009c02d0026005c094805c80bf1774881802f1d6d00f601e8057814605b459f8038807b00e40f480390326016a01cc02d0072005c02b80c100c22ddc086803d17521684035805e80c300b402b80c10072005c03782551706026c03880611752038415984cd16c60494049829a80c301d400a802d002e00e402b806f04aa03045c1809b04864a3c3b0877b028e13c4073806080e3090c0608499028e2e64033928f0ec601c203ac23900e901be0378075805a37da019c71907f61774279803280df00b4060801700ce00b401c8057028e27ac1628ba900de1e145cc406f81ce13c412180710ee61dec030d22105562d8a02fc3fb00e9015e01689e1058637da029c367027100e60168039002e0a3c0298057034a00b400b80a500ce017c5d18ba70e4a029428e84d11046468460c8819157e05ac04d8b8722d60e0423f812b175e0acc5b3405b8352057202bc05b0259014e0f4802d0073016c5d3402d80a600e400b802d00ce06f2016c01700d600b2029c0090072005c02980610b42089c2ee805700b9018601c805300ae018417c800900de06f411381a10bba01dc30689d710a61d9c3e2807d16e602d405c84ed074e05ac23f8b7509ee1fc2037c06105f600e40298057001201bc07981fb1d6d01be01c807d007201ba03bc05700eb1774391406f80a6015c75a4065806e07f48e5905c80c3014c01c8017000a015e1f9830480a7086401c80bd02da005c1fa82fb000900e6004801700a601bc02b8215005200e41478bae80733f0400b85dd00c20fec052803901ae0604320806480c30cbc88192dd005e0d9c06d901680af01bc014806f00a6002400b807500c20024029806f00ea015c00b85dd142e214c03b81c7176e00e203bc00900a601bc03a80170642015c004805300de01d400b85dd142e212c423830f0d5e1374367864116fd01d65d78113174602945c387190b09015e02b817280df014c4af80090a0a53f2030c061014619345c4405380de02fc029405787f6020a029c0530012005c02b816d029a018403a8067012613cc10c80e708ee02ca02bc0530012015c05189e707f6038a038c10301ce11dc091405780de014c02b801700e2014c09884f30bba1c6402b801700ee071c1f085e70c1e212c423930d03b60aac03cc285002901de09880370e6a005c2ff852d1d8612dc0c08c2d012e389c155897480e3177403383fb00e22774881847713b501c61fd85dd0e3213cc9368dd480df017c02dc28f002d015e00b849b051e017a029c1af09ee0e3c02f8683058625aa00bc07303c2016c534800914de03bc00b805314ce0fec2ee84f72211014e02980570912298a02bca6300b629a40048a6f00ae014c039864100ca17e4532821514c1005e077805b14d20024537807300a607844d1832b14aa0fec15580170029016e039805300b60ac415582b3134600545378643115d016e03981e114aa016c16282c314de0cac4d1405b94aa01cc0f08053002a016c1648a6f0d62190c95f8a6280b7) (q (ReplayFast.packedGroup 5 0x7c400e401b8a5e006a00ec241233d006e00e80151a7e3e543c787970f4a1f6401381f1000a1fc400d801f1c25009e0f880051c523a640318e72803b009c00e87ff0036152a013c01d003f007c1d8803a803f001400f834b0b2d007e1208eb6803b007c00e8ed907723e7200ec119003e0014120401ba136192404e40058032006c17c8001012a001468181f302c1006e00e807d003608d200ec01d00fa006c1988029004e07cc11c802123663d2c21f8162805307cc00e8239005200848618f23056e0192014c07d004f03cc025401d802a0074082852e803b005412c8021003a025496c8247110500760828021003a00540f98bc4803b041400a80f303e6091c7a54019805a00a400c8217004e0074039402d805e006401382bd135900a6014802f005a26ca017c029005e00640a08073154e009c5ac8060805f01cc38c85dd004e006410b802f112a0022017c073003a059a00cc027005e0af400c402f856e009a016c2bd004f00b400b8281004d00b60188017034600a403992710f9a00b401789b2805b005c0d18031005a01ca017c02f00e500c60148141002e068c0398031032e49c43e488470562182c0ea4031802e00a40a081e3050200540cb82a9024a0aac0ea402f81de0fec51e402d81de0fec1694029858a005415f80238502005a004c20f00110076107888f0011004615e8011056e0afc39b807d005e1a9c4a08bed11ca25c439b805500363222008c2bf00220322004c01d006e00a40048011057e00b402c80231596283c15e89c0805b00dc15e8031006e0024008802900ce00b401989ba806300a4004806700be00b601b801101521c6c1fc805b057a022a004c029051e00dc07e8067005a2b240048ad107f617740188007158500c60268eb6805b0a3c01480fd00ce283c10589be80530a3c01b8157002207240d2828f02ae00dc15f81cb0022072402e80d4804b0adc01b402380ce072a00ec037003a0af44cf401d803a28a40f28009145a00cc039401d806e28940f2807308061c9415e899f09ca039c19a824c801f003415e896a801b00042da802101e60034007820b02b2057c1c782bd05860ac400b801500161fb400e86fd18da008c829820d022206d4018822f0985008e0a98159041600841028835098a043c386826504fe0b1a00ec00b0fda00540008393054e01441de8590801f0034007800b056e003c24d800d00161a5c36682d5093216d42dd8001006e014c00e820704122a1436984bc803b0004628822d04dd003e00780f300421fb401f800d0b7600040118037056e1cdc1788c3b0bae007443e8110804700040078021004630ec39588688047) (ReplayFast.packedGroup 4 0xc0128001000e0072000c0170032004400080048007008c07980230042005c0048003004a008c007800d00020a9400a82a700a2006408a8469077e398a001c025004600640248017001200345f482a505c6006c0f58013003e000c125800a8047005c01180110031008e01180258056005a007c239001d004e11c8012804708e4022401f83fa33d200ec239184d006e11c920a802b08e49d2400380063d9a005c0031fc100167cc8003802a000c010800a80070064002801503e6002c001922d181a055200ac019002a0004002801c802b005401281fd0032001400f88748007000c11e8021179d002e2e580038036000c317800b11ca027c93b40038036005400580030a5d007e00281f303e239ec8e58ed080370adc00bc01705120062006c19d001a06da005c01b049e002c0688005003e0b94152820f057a4e749d28c390aa215240fb801910fa077c607401f8036093c0058017004644f43d485510a92009c00f800d031d007e002837b003d009e005801506321a9c0674023806e006c12780270052008c007807e804f00dc00d824f0016009c014c20504be0402013c037004600840c387ed131d008e002801fa936006200dc01b00420014128862f24162f4c31d801f05c60064008820f0156198c67a401f803609440118014803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31976 : (runProg 6 (evenMask 217) (s31976,get4 s31976 0) p31976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h76 h84 h86 h88 h94 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R Z7256 u82 82),(R u1 Z3 1)⟩,⟨Z1142,(R Z5174 u106 106),Z1142,Z1142⟩,⟨Z2049,Z5832,Z2049,Z2049⟩,⟨Z2855,Z6675,Z2855,Z2855⟩⟩,⟨⟨Z194,(R Z3982 u84 84),(R Z7613 u104 104),Z194⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5287 u84 84),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2254,(R Z6004 u104 104),Z2254,Z2254⟩,⟨(R u127 Z3063 127),Z6810,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4769 u84 84),(R Z7824 u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5547,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2397 u106 106),Z6158,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4888 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u49 Z2597 49),(R Z6544 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7062,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7282 u82 82),(R u65 Z29 65)⟩,⟨Z1235,(R Z5212 u84 84),Z1235,Z1235⟩,⟨Z2135,(R Z5848 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6712 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4210 u84 84),(R Z7748 u104 104),(R u79 Z328 79)⟩,⟨Z1492,(R Z5306 u84 84),Z1492,Z1492⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6034 u70 70) u82 82),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3118,Z6851,Z3118,Z3118⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4810,(R Z7844 u118 118),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨Z2476,(R (R Z6208 u82 82) u104 104),Z2476,Z2476⟩,⟨(R u63 Z3270 63),(R Z6997 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5059 u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1927 38),Z5743,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2666,Z6572,Z2666,Z2666⟩,⟨Z3505,(R Z7138 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7360 u118 118),(R u65 Z70 65)⟩,⟨Z1296,(R Z5235 u84 84),Z1296,Z1296⟩,⟨Z2152,Z5866,Z2152,Z2152⟩,⟨Z2977,Z6738,Z2977,Z2977⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4379,Z7765,(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1542 94),Z5463,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2340,(R Z6078 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R Z6872 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z676,Z4834,Z676,Z676⟩,⟨Z1826,Z5607,Z1826,Z1826⟩,⟨(R u49 Z2522 49),Z6275,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,(R (R Z7017 u70 70) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5101,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1944 38),(R Z5769 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2695 u84 84),Z6611,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3591,Z7163,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R (R Z7469 u85 85) u104 104),(R u65 Z130 65)⟩,⟨Z1382,(R Z5260 u84 84),Z1382,Z1382⟩,⟨Z2229,Z5959,Z2229,Z2229⟩,⟨(R Z3012 u106 106),(R Z6761 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4650 u106 106),(R Z7794 u118 118),(R u12 Z460 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5525 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u38 Z2359 38),(R Z6104 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u94 Z3216 94),(R Z6895 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z719 u70 70),Z4864,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1846,(R Z5656 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2542 49),Z6428,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R (R Z7034 u70 70) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z967 u84 84),Z5144,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2033 38),Z5786,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2806,(R Z6642 u104 104),Z2806,Z2806⟩,⟨Z3645,(R Z7187 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R (R Z7265 u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u88 Z1165 88),Z5178,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2084,Z5836,Z2084,Z2084⟩,⟨Z2871,(R Z6683 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R Z7617 u104 104),(R u65 Z233 65)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5291 u84 84),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u12 Z2258 12),Z6011,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3085,Z6815,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4773 u84 84),(R (R Z7828 u104 104) u118 118),(R u79 Z551 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5559 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4892,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,Z5731,Z1887,Z1887⟩,⟨(R u113 Z2621 113),Z6551,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z7100 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7287 u82 82),(R u1 Z36 1)⟩,⟨Z1262,(R Z5218 u84 84),Z1262,Z1262⟩,⟨Z2140,Z5854,Z2140,Z2140⟩,⟨(R u113 Z2940 113),(R Z6721 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4242 u84 84),(R (R Z7752 u104 104) u118 118),(R u79 Z344 79)⟩,⟨(R u94 Z1530 94),(R Z5310 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2295,(R Z6040 u70 70),Z2295,Z2295⟩,⟨(R Z3122 u92 92),(R Z6856 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z630 15),Z4814,(R Z7849 u118 118),(R u15 Z630 15)⟩,⟨Z1813,Z5582,Z1813,Z1813⟩,⟨Z2492,(R Z6220 u82 82),Z2492,Z2492⟩,⟨(R u63 Z3274 63),(R (R Z7002 u70 70) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5067 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1932 38),Z5749,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2670,Z6580,Z2670,Z2670⟩,⟨Z3539,(R Z7150 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7377 u104 104),(R u1 Z92 1)⟩,⟨(R u28 Z1303 28),(R (R Z5240 u84 84) u106 106),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨Z2986,Z6744,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z420 1),Z4454,(R Z7769 u104 104),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5504,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2345,(R Z6083 u70 70),Z2345,Z2345⟩,⟨Z3182,(R Z6876 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z693,Z4851,Z693,Z693⟩,⟨Z1830,Z5613,Z1830,Z1830⟩,⟨(R u113 Z2527 113),(R Z6288 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7021 u70 70) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z887 u22 22),(R Z5108 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2002,(R Z5773 u106 106),Z2002,Z2002⟩,⟨(R Z2699 u84 84),Z6620,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3615,(R Z7168 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3868,Z7588,(R u12 Z159 12)⟩,⟨(R Z1392 u92 92),(R Z5264 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨(R Z3016 u106 106),(R Z6772 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u12 Z475 12),Z4694,(R Z7798 u104 104),(R u12 Z475 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2363 38),Z6130,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4876 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,Z5662,Z1853,Z1853⟩,⟨(R u49 Z2546 49),(R Z6442 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7040 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z974,(R Z5150 u106 106),Z974,Z974⟩,⟨Z2037,(R Z5818 u106 106),Z2037,Z2037⟩,⟨(R u63 Z2815 63),(R (R Z6648 u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R (R Z7220 u82 82) u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R (R Z7273 u82 82) u104 104),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5182,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,(R Z5840 u106 106),Z2108,Z2108⟩,⟨(R Z2884 u24 24),(R Z6695 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u38 Z260 38),Z4130,(R Z7734 u104 104),(R u38 Z260 38)⟩,⟨(R u28 Z1416 28),(R (R Z5295 u84 84) u106 106),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u12 Z2262 12),Z6019,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3092,Z6842,Z3092,Z3092⟩⟩,⟨⟨(R Z562 u76 76),(R Z4780 u84 84),(R (R Z7832 u104 104) u118 118),(R Z562 u76 76)⟩,⟨Z1786,(R Z5568 u106 106),Z1786,Z1786⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6968 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4896,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,(R Z5735 u106 106),Z1917,Z1917⟩,⟨(R u113 Z2632 113),Z6559,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7291 u82 82),(R u1 Z40 1)⟩,⟨Z1283,(R Z5223 u84 84),Z1283,Z1283⟩,⟨Z2144,Z5858,Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6725 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z4318,(R Z7757 u118 118),Z366⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5424 u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2326,(R Z6064 u70 70),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z6864 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4819 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2503,(R (R Z6228 u82 82) u118 118),Z2503,Z2503⟩,⟨(R u127 Z3294 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z5071 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1936 38),(R Z5761 u106 106),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2678,Z6591,Z2678,Z2678⟩,⟨Z3553,(R Z7155 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R Z7382 u104 104),(R u65 Z115 65)⟩,⟨(R u94 Z1321 94),(R Z5245 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2191,Z5915,Z2191,Z2191⟩,⟨Z2990,(R Z6748 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R Z4561 u106 106),(R Z7779 u104 104),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5508,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2350 38),(R Z6090 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3199 u30 30),(R Z6881 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),Z4855,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1834,Z5629,Z1834,Z1834⟩,⟨(R u113 Z2531 113),(R Z6312 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R (R Z7025 u70 70) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z922,Z5114,Z922,Z922⟩,⟨Z2022,Z5778,Z2022,Z2022⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7172 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,Z3876,Z7597,Z174⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5269 u84 84),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2241,Z5991,Z2241,Z2241⟩,⟨(R u127 Z3045 127),Z6778,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z502,Z4714,(R Z7810 u118 118),Z502⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2367,Z6139,Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4880,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1860,Z5709,Z1860,Z1860⟩,⟨(R u49 Z2550 49),Z6534,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7048 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u28 Z984 28),Z5155,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u38 Z2041 38),Z5823,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2837 127),Z6656,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R (R Z7225 u82 82) u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7277 u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5190,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5844 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6703 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4198 u84 84),Z7740,(R u15 Z308 15)⟩,⟨(R Z1470 u30 30),(R Z5300 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2276,Z6028,Z2276,Z2276⟩,⟨Z3108,(R Z6846 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4799,Z7839,(R u28 (R u12 Z579 12) 28)⟩,⟨Z1796,Z5572,Z1796,Z1796⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6993 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4900,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1922 u102 102),Z5739,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6564 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7133,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7331,(R u1 Z44 1)⟩,⟨Z1288,(R Z5231 u84 84),Z1288,Z1288⟩,⟨Z2148,Z5862,Z2148,Z2148⟩,⟨(R u113 Z2958 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4362,(R Z7761 u118 118),(R Z378 u24 24)⟩,⟨(R u94 Z1538 94),Z5443,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2330,(R (R Z6073 u70 70) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z6868 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4823,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨(R u49 Z2511 49),Z6260,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R Z7011 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5091,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1940 38),Z5765,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2685,Z6600,Z2685,Z2685⟩,⟨Z3561,Z7159,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R Z7397 u118 118),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z5251 u84 84) u106 106),Z1341,Z1341⟩,⟨Z2218,Z5943,Z2218,Z2218⟩,⟨Z3002,(R (R Z6757 u82 82) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4634,(R Z7785 u118 118),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5517,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2354,(R (R Z6095 u70 70) u118 118),Z2354,Z2354⟩,⟨Z3209,(R Z6891 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u94 Z709 94),Z4860,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1838,Z5643,Z1838,Z1838⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R (R Z7029 u70 70) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z960,Z5140,Z960,Z960⟩,⟨(R Z2028 u104 104),Z5782,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2755,(R Z6635 u104 104),Z2755,Z2755⟩,⟨Z3639,(R Z7183 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R Z7605 u104 104),(R Z190 u84 84)⟩,⟨(R u28 Z1401 28),(R Z5274 u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u12 Z2249 12),Z5996,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3056 127),(R Z6788 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4756,(R Z7820 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R (R Z6912 u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4884 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),Z5714,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2575 113),Z6540,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z7052 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R Z1046 u22 22),Z5167,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2045 38),Z5827,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2847 127),(R Z6666 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7251 u82 82),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z7258 u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R Z1154 u24 24),(R Z5175 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2050,Z5833,Z2050,Z2050⟩,⟨Z2859,Z6676,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z3998,(R Z7614 u104 104),(R u1 Z200 1)⟩,⟨(R u28 Z1407 28),(R Z5288 u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u12 Z2255 12),Z6006,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3071,(R Z6811 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4770 u84 84),(R (R Z7825 u104 104) u118 118),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5548,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2398 u102 102),Z6159,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),(R Z6919 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4889,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z5728,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2598 49),Z6546,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7065,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7284 u82 82),(R u65 Z31 65)⟩,⟨Z1236,(R Z5214 u84 84),Z1236,Z1236⟩,⟨Z2137,(R Z5849 u106 106),Z2137,Z2137⟩,⟨(R u49 Z2921 49),(R Z6713 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4211 u84 84),(R Z7749 u104 104),(R u79 Z331 79)⟩,⟨(R Z1499 u85 85),(R Z5307 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6035 u70 70) u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3119 u92 92),Z6853,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u12 Z587 12),Z4811,(R Z7846 u118 118),(R u12 Z587 12)⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨Z2477,(R Z6211 u82 82),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R Z6998 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5062 u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1928 38),Z5745,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2667,(R Z6574 u104 104),Z2667,Z2667⟩,⟨Z3506,(R Z7143 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3800,Z7361,(R (R Z87 u70 70) u82 82)⟩,⟨Z1297,(R Z5236 u84 84),Z1297,Z1297⟩,⟨Z2153,Z5867,Z2153,Z2153⟩,⟨Z2978,Z6740,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4422,(R Z7766 u118 118),Z406⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5471,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2342,(R Z6079 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6873,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,Z4838,Z682,Z682⟩,⟨Z1827,Z5609,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6276,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R Z7018 u70 70) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5102,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5770 u106 106),Z1977,Z1977⟩,⟨(R Z2696 u84 84),Z6612,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3595,Z7164,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R (R Z7470 u85 85) u104 104),Z141⟩,⟨(R Z1388 u92 92),(R (R Z5261 u84 84) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2230,Z5960,Z2230,Z2230⟩,⟨Z3013,(R (R Z6762 u82 82) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u12 Z463 12),(R Z4658 u106 106),Z7795,(R u12 Z463 12)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5528,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2360,Z6108,Z2360,Z2360⟩,⟨(R u94 Z3219 94),(R Z6896 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4865,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,Z5659,Z1847,Z1847⟩,⟨(R u49 Z2543 49),Z6431,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z7035 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z969,Z5145,Z969,Z969⟩,⟨(R u38 Z2034 38),Z5787,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z2808 63),(R Z6643 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z7267 u82 82),(R u1 Z15 1)⟩,⟨Z1174,Z5179,Z1174,Z1174⟩,⟨Z2099,Z5837,Z2099,Z2099⟩,⟨(R Z2881 u24 24),(R Z6684 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z4039,Z7623,(R u65 Z238 65)⟩,⟨(R u28 Z1412 28),(R (R Z5292 u84 84) u106 106),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2259,Z6012,Z2259,Z2259⟩,⟨(R u28 Z3086 28),Z6817,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4774 u84 84),(R Z7829 u104 104),(R u79 Z555 79)⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6929 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4893,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z5732 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2622 113),Z6552,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7104,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R (R Z7288 u82 82) u118 118),(R u1 Z37 1)⟩,⟨Z1264,(R Z5220 u84 84),Z1264,Z1264⟩,⟨Z2141,Z5855,Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R Z6722 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4246 u84 84),(R Z7753 u104 104),(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5311 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2300,(R Z6051 u70 70),Z2300,Z2300⟩,⟨(R Z3123 u92 92),Z6860,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4815,(R Z7851 u118 118),(R u15 Z634 15)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨Z2493,(R Z6222 u82 82),Z2493,Z2493⟩,⟨(R u127 Z3291 127),(R Z7003 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5068 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1933 38),Z5750,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2671,Z6583,Z2671,Z2671⟩,⟨Z3540,(R Z7152 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R Z7378 u104 104),(R u1 Z102 1)⟩,⟨(R u28 Z1304 28),(R Z5242 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2158,(R Z5879 u70 70),Z2158,Z2158⟩,⟨Z2987,Z6745,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),Z4458,(R Z7776 u104 104),(R u1 Z426 1)⟩,⟨(R u94 Z1549 94),Z5505,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2347,(R Z6084 u70 70),Z2347,Z2347⟩,⟨Z3188,Z6878,Z3188,Z3188⟩⟩,⟨⟨(R Z694 u30 30),(R Z4852 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1831,Z5614,Z1831,Z1831⟩,⟨(R u113 Z2528 113),Z6292,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7022 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z888,Z5111,Z888,Z888⟩,⟨Z2015,Z5774,Z2015,Z2015⟩,⟨Z2700,(R Z6622 u118 118),Z2700,Z2700⟩,⟨Z3617,Z7169,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3873,(R Z7590 u104 104),Z160⟩,⟨Z1393,(R Z5265 u84 84),Z1393,Z1393⟩,⟨Z2237,(R Z5970 u85 85),Z2237,Z2237⟩,⟨(R Z3017 u106 106),Z6774,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z478,Z4696,(R Z7800 u104 104),Z478⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2364,Z6131,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z6900 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4877,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1854,Z5669,Z1854,Z1854⟩,⟨(R u49 Z2547 49),(R Z6443 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7043 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u28 Z978 28),Z5151,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2038,(R Z5819 u106 106),Z2038,Z2038⟩,⟨(R u63 Z2820 63),(R Z6651 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3656,(R Z7222 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R Z7274 u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5183,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2109,(R Z5841 u106 106),Z2109,Z2109⟩,⟨(R Z2885 u24 24),(R Z6696 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),Z4138,Z7735,(R u38 Z262 38)⟩,⟨Z1447,(R (R Z5296 u84 84) u106 106),Z1447,Z1447⟩,⟨Z2263,(R Z6022 u118 118),Z2263,Z2263⟩,⟨Z3099,Z6843,Z3099,Z3099⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4781 u84 84),(R Z7835 u118 118),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1787,(R Z5569 u106 106),Z1787,Z1787⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4897,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),(R Z5736 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6560,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7130 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R (R Z7292 u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z1285,(R Z5224 u84 84),Z1285,Z1285⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R Z6726 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4322,Z7758,(R Z374 u24 24)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5427,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2327,(R Z6067 u70 70),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6865 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4820,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨(R Z2504 u104 104),(R Z6232 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3295 127),(R Z7008 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z5072 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1937 38),Z5762,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2679,(R Z6594 u118 118),Z2679,Z2679⟩,⟨Z3555,(R (R Z7156 u104 104) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,Z7387,(R u65 Z116 65)⟩,⟨Z1324,(R Z5246 u84 84),Z1324,Z1324⟩,⟨Z2212,Z5931,Z2212,Z2212⟩,⟨Z2991,(R Z6751 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4570,(R (R Z7780 u104 104) u118 118),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5510,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2351,(R Z6091 u70 70),Z2351,Z2351⟩,⟨(R Z3200 u30 30),Z6882,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),Z4856,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1835,Z5630,Z1835,Z1835⟩,⟨(R u113 Z2533 113),(R Z6320 u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7026 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z936,Z5116,Z936,Z936⟩,⟨(R Z2024 u104 104),Z5779,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2738 113),(R Z6631 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R Z7175 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z180,Z3878,(R Z7598 u104 104),Z180⟩,⟨(R u28 Z1398 28),(R (R Z5270 u84 84) u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2242,Z5992,Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R Z6783 u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4722,(R Z7815 u118 118),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5538,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2368 38),Z6140,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3239 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4881,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1864,(R Z5710 u106 106),Z1864,Z1864⟩,⟨(R u49 Z2551 49),Z6535,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R Z7049 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u28 Z985 28),Z5156,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u38 Z2042 38),Z5824,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2840 127),Z6659,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R Z7248 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7278 u82 82),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5192,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5845 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2912,(R Z6704 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),(R Z4202 u84 84),(R Z7741 u104 104),(R u15 Z309 15)⟩,⟨(R Z1471 u30 30),(R Z5301 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2285,(R Z6030 u70 70),Z2285,Z2285⟩,⟨Z3109,Z6847,Z3109,Z3109⟩⟩,⟨⟨(R u12 Z580 12),Z4801,(R Z7840 u118 118),(R u12 Z580 12)⟩,⟨Z1797,Z5573,Z1797,Z1797⟩,⟨Z2454,(R Z6202 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4901,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,⟨Z2647,Z6566,Z2647,Z2647⟩,⟨Z3498,Z7134,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z7355 u104 104),(R u1 Z45 1)⟩,⟨(R u28 Z1290 28),(R Z5232 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2149,Z5863,Z2149,Z2149⟩,⟨Z2965,(R Z6730 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z379 u24 24),Z4366,Z7762,(R Z379 u24 24)⟩,⟨(R u94 Z1539 94),(R Z5457 u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2331,(R (R Z6074 u70 70) u104 104),Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6869,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4824,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1823,Z5604,Z1823,Z1823⟩,⟨(R u49 Z2514 49),Z6264,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z7013 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5098,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1941 38),Z5766,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2687,(R Z6603 u104 104),Z2687,Z2687⟩,⟨Z3582,Z7160,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R (R Z7446 u85 85) u104 104),(R u65 Z127 65)⟩,⟨(R u28 Z1343 28),(R Z5255 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2219,(R Z5947 u118 118),Z2219,Z2219⟩,⟨Z3004,(R Z6758 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),Z4636,Z7788,(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5518,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2355,(R (R Z6096 u70 70) u118 118),Z2355,Z2355⟩,⟨(R u94 Z3210 94),(R Z6892 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z710,(R Z4861 u106 106),Z710,Z710⟩,⟨Z1840,Z5647,Z1840,Z1840⟩,⟨(R u113 Z2538 113),Z6411,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z7030 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R Z964 u84 84),(R Z5141 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,Z5783,Z2029,Z2029⟩,⟨(R u38 Z2756 38),(R Z6636 u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3641,(R Z7184 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3883,Z7607,(R (R Z191 u76 76) u84 84)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5275 u84 84),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u12 Z2251 12),Z5998,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3057 127),(R Z6790 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4757,(R (R Z7821 u104 104) u118 118),(R Z510 u106 106)⟩,⟨(R u38 Z1723 38),Z5543,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2390,Z6151,Z2390,Z2390⟩,⟨(R u127 Z3248 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4885 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1868,Z5715,Z1868,Z1868⟩,⟨Z2594,(R Z6541 u104 104),Z2594,Z2594⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩,⟨⟨(R Z1048 u22 22),Z5168,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z2046 38),Z5828,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2849 127),(R Z6667 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,(R Z7253 u82 82),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R Z7260 u82 82),(R u1 Z6 1)⟩,⟨(R u88 Z1161 88),(R Z5176 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2055,Z5834,Z2055,Z2055⟩,⟨Z2860,Z6679,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),(R Z4022 u106 106),(R Z7615 u104 104),(R u1 Z201 1)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5289 u84 84),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2256,Z6007,Z2256,Z2256⟩,⟨Z3073,Z6812,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z530 15),(R Z4771 u84 84),(R Z7826 u104 104),(R u15 Z530 15)⟩,⟨(R Z1761 u102 102),Z5549,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6163 u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6922 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4890,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1874 38),Z5729,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2609 49),Z6547,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z7067,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7285 u82 82) u118 118),(R u65 Z34 65)⟩,⟨Z1257,(R (R Z5215 u84 84) u106 106),Z1257,Z1257⟩,⟨Z2138,(R Z5850 u106 106),Z2138,Z2138⟩,⟨(R u49 Z2927 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4226 u84 84) u106 106),(R Z7750 u104 104),(R u79 Z335 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5308 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2293 u76 76),(R (R Z6036 u70 70) u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3120 u92 92),(R Z6854 u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4812,Z7847,(R u15 Z621 15)⟩,⟨Z1809,Z5579,Z1809,Z1809⟩,⟨Z2478,(R Z6212 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z5063 u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1930 38),Z5747,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2668,(R Z6575 u104 104),Z2668,Z2668⟩,⟨Z3517,(R Z7145 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7363 u104 104),Z88⟩,⟨Z1298,(R Z5237 u84 84),Z1298,Z1298⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨Z2981,(R Z6741 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),Z4426,Z7767,(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5499,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2343,(R Z6080 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6874,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4846,Z689,Z689⟩,⟨Z1828,(R Z5610 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2525 113),Z6283,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7019 u70 70) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z885 u22 22),Z5104,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1978,(R Z5771 u106 106),Z1978,Z1978⟩,⟨(R Z2697 u84 84),Z6616,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3613,(R Z7165 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3861,(R (R Z7471 u85 85) u104 104),(R u12 Z149 12)⟩,⟨(R Z1389 u92 92),(R Z5262 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2231,(R Z5962 u82 82),Z2231,Z2231⟩,⟨(R Z3014 u106 106),(R Z6763 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u12 Z471 12),Z4678,(R Z7796 u118 118),(R u12 Z471 12)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5529,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2361,(R Z6112 u85 85),Z2361,Z2361⟩,⟨(R u94 Z3222 94),(R Z6897 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4866,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,Z5660,Z1848,Z1848⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R Z7036 u70 70) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u28 Z972 28),Z5146,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2035,Z5788,Z2035,Z2035⟩,⟨(R u63 Z2811 63),(R (R Z6646 u104 104) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R Z7217 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R (R Z7270 u82 82) u118 118),(R u1 Z16 1)⟩,⟨(R Z1181 u85 85),Z5180,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2104,(R Z5838 u106 106),Z2104,Z2104⟩,⟨(R Z2882 u24 24),Z6691,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4042,Z7631,(R (R Z244 u70 70) u85 85)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5293 u84 84) u106 106),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u12 Z2260 12),Z6014,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u28 Z3087 28),Z6839,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4776 u84 84),(R (R Z7830 u104 104) u118 118),(R u79 Z556 79)⟩,⟨Z1770,Z5563,Z1770,Z1770⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6174 u82 82) u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4894,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,(R Z5733 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2623 113),Z6555,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7105 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7289 u82 82),(R u1 Z38 1)⟩,⟨Z1265,(R Z5221 u84 84),Z1265,Z1265⟩,⟨Z2142,Z5856,Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z6723 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,(R Z4250 u84 84),Z7754,Z349⟩,⟨(R u94 Z1532 94),(R Z5312 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2318,(R Z6062 u70 70),Z2318,Z2318⟩,⟨Z3124,(R Z6861 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),Z4816,(R Z7852 u118 118),(R u79 Z645 79)⟩,⟨Z1815,Z5584,Z1815,Z1815⟩,⟨(R Z2501 u104 104),(R (R Z6226 u82 82) u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3292 127),(R Z7005 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z5069 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),Z5751,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2672,Z6584,Z2672,Z2672⟩,⟨Z3542,(R Z7153 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R Z7380 u104 104),(R u1 Z104 1)⟩,⟨Z1308,(R Z5243 u84 84),Z1308,Z1308⟩,⟨Z2162,Z5883,Z2162,Z2162⟩,⟨Z2988,(R Z6746 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R Z7777 u104 104),(R u65 Z434 65)⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨Z2348,(R Z6087 u70 70),Z2348,Z2348⟩,⟨Z3194,(R Z6879 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u30 30),Z4853,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1832,Z5627,Z1832,Z1832⟩,⟨(R u113 Z2529 113),(R Z6310 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7023 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R Z889 u22 22),Z5112,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2016,Z5775,Z2016,Z2016⟩,⟨(R u49 Z2706 49),(R Z6623 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R Z7170 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,Z7594,(R u12 Z161 12)⟩,⟨(R u28 Z1395 28),(R Z5266 u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨Z3018,Z6776,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4698,(R (R Z7801 u104 104) u118 118),Z484⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2365 38),Z6135,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3235 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4878,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1858,(R Z5689 u106 106),Z1858,Z1858⟩,⟨(R u49 Z2548 49),(R Z6444 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R (R Z7046 u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u28 Z979 28),Z5153,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2039,(R Z5820 u106 106),Z2039,Z2039⟩,⟨(R u63 Z2826 63),(R Z6652 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z7223 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R (R Z7275 u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R u88 Z1216 88),Z5186,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2121,(R Z5842 u106 106),Z2121,Z2121⟩,⟨(R u88 Z2892 88),Z6700,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z268 u22 22),Z4174,Z7736,(R Z268 u22 22)⟩,⟨Z1464,(R (R Z5297 u84 84) u106 106),Z1464,Z1464⟩,⟨Z2273,(R Z6023 u118 118),Z2273,Z2273⟩,⟨Z3100,Z6844,Z3100,Z3100⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4782 u84 84),Z7836,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1788,(R Z5570 u106 106),Z1788,Z1788⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6970 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4898,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z5737 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),(R Z6562 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7131,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R Z7325 u104 104),(R u1 Z42 1)⟩,⟨Z1286,(R Z5225 u84 84),Z1286,Z1286⟩,⟨Z2146,Z5860,Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R Z6727 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4326,Z7759,(R Z376 u24 24)⟩,⟨(R u94 Z1536 94),Z5428,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2328,(R Z6068 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6866 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4821,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1820,Z5598,Z1820,Z1820⟩,⟨(R Z2505 u104 104),Z6255,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3296 127),(R (R Z7009 u70 70) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z810 u76 76),Z5088,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1938 38),Z5763,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2681,(R Z6595 u118 118),Z2681,Z2681⟩,⟨Z3559,(R Z7157 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R Z7395 u118 118),(R u65 Z117 65)⟩,⟨(R u94 Z1333 94),(R Z5247 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2214,Z5935,Z2214,Z2214⟩,⟨Z2992,(R Z6754 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4574,(R Z7781 u104 104),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5511,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2352,(R Z6092 u70 70),Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R Z6883 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z704,Z4857,Z704,Z704⟩,⟨Z1836,(R Z5634 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2534 113),(R Z6331 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7027 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z940,Z5121,Z940,Z940⟩,⟨(R Z2025 u104 104),Z5780,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2743 113),(R Z6632 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7178 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3879,Z7601,(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1399 28),(R Z5271 u84 84),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2245,Z5994,Z2245,Z2245⟩,⟨(R u127 Z3050 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4751 u84 84),(R Z7818 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5539,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2377,(R Z6142 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4882,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1865 u104 104),Z5712,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2569 113),Z6536,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R Z7050 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z986,(R Z5165 u106 106),Z986,Z986⟩,⟨(R u38 Z2043 38),Z5825,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2841 127),Z6662,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3688,(R Z7249 u82 82),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7279 u82 82),(R u65 Z26 65)⟩,⟨(R u88 Z1228 88),(R Z5208 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2133 u106 106),(R Z5846 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2914 49),Z6706,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4206 u84 84),Z7745,(R u15 Z317 15)⟩,⟨(R u94 Z1479 94),(R Z5303 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2289 u106 106),(R Z6031 u70 70),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3111,(R Z6849 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4802,(R Z7842 u118 118),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1798,Z5574,Z1798,Z1798⟩,⟨Z2465,(R Z6204 u82 82),Z2465,Z2465⟩,⟨(R u63 Z3268 63),(R Z6995 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4902,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1925 38),Z5741,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2664,Z6568,Z2664,Z2664⟩,⟨Z3500,(R Z7135 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7356,(R u65 Z63 65)⟩,⟨(R u28 Z1291 28),(R Z5233 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2150,Z5864,Z2150,Z2150⟩,⟨Z2968,(R Z6731 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z385 88),Z4370,Z7763,(R u88 Z385 88)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5461,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2338,(R (R Z6075 u70 70) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6870,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4825,Z669,Z669⟩,⟨Z1824,Z5605,Z1824,Z1824⟩,⟨(R u49 Z2515 49),(R Z6266 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3300 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5099,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1942 38),Z5767,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2690,(R Z6604 u104 104),Z2690,Z2690⟩,⟨Z3585,(R Z7161 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R Z7450 u85 85),(R u65 Z128 65)⟩,⟨Z1356,(R Z5256 u84 84),Z1356,Z1356⟩,⟨Z2223,(R Z5955 u70 70),Z2223,Z2223⟩,⟨Z3006,(R Z6759 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),Z4642,Z7790,(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5519,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2356 38),(R Z6098 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3213 94),(R Z6893 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4862,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1843,Z5650,Z1843,Z1843⟩,⟨(R u113 Z2540 113),Z6412,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R Z7031 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R Z965 u84 84),Z5142,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z2031 38),Z5784,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u38 Z2767 38),(R Z6639 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3642,(R Z7185 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3885,Z7609,(R (R Z192 u76 76) u84 84)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5276 u84 84),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u12 Z2252 12),Z6000,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3061 127),Z6808,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4761 u106 106),(R Z7822 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1736,(R Z5544 u106 106),Z1736,Z1736⟩,⟨(R (R Z2395 u102 102) u106 106),Z6152,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4886 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1869 u104 104),Z5716,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2595 49),(R Z6542 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,Z7058,Z3454,Z3454⟩⟩,⟨⟨Z1129,(R Z5172 u106 106),Z1129,Z1129⟩,⟨Z2047,Z5830,Z2047,Z2047⟩,⟨(R u127 Z2850 127),(R Z6668 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7254 u82 82),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R Z7262 u82 82),(R u1 Z9 1)⟩,⟨(R u88 Z1162 88),(R Z5177 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5835,Z2083,Z2083⟩,⟨Z2870,(R Z6682 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),(R Z4024 u106 106),(R (R Z7616 u104 104) u118 118),(R u1 Z213 1)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5290 u84 84),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u12 Z2257 12),Z6008,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u28 Z3080 28),Z6814,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4772 u84 84),(R Z7827 u104 104),(R u79 Z550 79)⟩,⟨(R Z1762 u106 106),Z5550,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6164 u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6923 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4891,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1880 38),Z5730,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2610 49),Z6548,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7077 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7286 u82 82),Z35⟩,⟨Z1259,(R Z5217 u84 84),Z1259,Z1259⟩,⟨Z2139,Z5853,Z2139,Z2139⟩,⟨(R u49 Z2932 49),(R Z6715 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4238 u84 84),(R Z7751 u104 104),(R u79 Z341 79)⟩,⟨(R u94 Z1529 94),(R Z5309 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6038 u70 70),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3121 u92 92),Z6855,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4813,(R Z7848 u118 118),(R u15 Z622 15)⟩,⟨Z1812,Z5581,Z1812,Z1812⟩,⟨Z2479,(R Z6216 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3273 63),(R Z7000 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5066 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),Z5748,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2669,(R Z6576 u104 104),Z2669,Z2669⟩,⟨Z3536,Z7149,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7367,(R u1 Z91 1)⟩,⟨(R u28 Z1302 28),(R Z5239 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2155,Z5870,Z2155,Z2155⟩,⟨Z2984,Z6742,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),(R Z4442 u106 106),(R Z7768 u118 118),(R u1 Z415 1)⟩,⟨(R u94 Z1545 94),Z5503,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2344,(R Z6082 u70 70),Z2344,Z2344⟩,⟨Z3177,Z6875,Z3177,Z3177⟩⟩,⟨⟨(R Z692 u30 30),Z4849,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1829,Z5612,Z1829,Z1829⟩,⟨(R u113 Z2526 113),(R Z6286 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z886 u22 22),Z5105,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2001,(R Z5772 u106 106),Z2001,Z2001⟩,⟨(R Z2698 u84 84),Z6619,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3614,Z7166,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3866,(R (R Z7477 u85 85) u118 118),(R u12 Z158 12)⟩,⟨(R Z1390 u92 92),(R Z5263 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2235,(R Z5964 u82 82),Z2235,Z2235⟩,⟨(R Z3015 u106 106),Z6769,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u12 Z472 12),Z4680,(R Z7797 u104 104),(R u12 Z472 12)⟩,⟨(R u88 Z1652 88),Z5530,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u38 Z2362 38),Z6120,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3224 u118 118),(R Z6898 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4867,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1852,Z5661,Z1852,Z1852⟩,⟨(R u49 Z2545 49),Z6438,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7037 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z973,Z5147,Z973,Z973⟩,⟨Z2036,(R Z5817 u106 106),Z2036,Z2036⟩,⟨(R u63 Z2814 63),(R (R Z6647 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z7219 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7272 u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5181,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R Z5839 u106 106),Z2107,Z2107⟩,⟨(R Z2883 u24 24),(R Z6694 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4122 u84 84),(R Z7632 u118 118),(R u38 Z251 38)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R Z5294 u84 84) u106 106),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u12 Z2261 12),Z6016,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u28 Z3091 28),(R Z6841 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4777 u84 84) u106 106),(R Z7831 u104 104),(R u79 Z557 79)⟩,⟨Z1785,(R Z5567 u106 106),Z1785,Z1785⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4895,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R Z5734 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2624 113),Z6558,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R (R Z7290 u82 82) u118 118),(R u1 Z39 1)⟩,⟨Z1282,(R Z5222 u84 84),Z1282,Z1282⟩,⟨Z2143,Z5857,Z2143,Z2143⟩,⟨(R u113 Z2947 113),(R (R Z6724 u70 70) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4314,Z7755,Z353⟩,⟨(R u94 Z1533 94),Z5420,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2319,(R Z6063 u70 70),Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6863 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4818,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,Z5585,Z1817,Z1817⟩,⟨(R Z2502 u104 104),(R (R Z6227 u82 82) u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3293 127),(R Z7006 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5070 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1935 38),Z5752,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2673,Z6590,Z2673,Z2673⟩,⟨Z3543,(R Z7154 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z113,Z3829,(R (R Z7381 u104 104) u118 118),Z113⟩,⟨(R u94 Z1320 94),(R Z5244 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2189,Z5903,Z2189,Z2189⟩,⟨Z2989,Z6747,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),Z4546,(R Z7778 u104 104),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5507,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2349,(R Z6088 u70 70),Z2349,Z2349⟩,⟨Z3198,Z6880,Z3198,Z3198⟩⟩,⟨⟨(R Z696 u30 30),Z4854,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1833,Z5628,Z1833,Z1833⟩,⟨(R u113 Z2530 113),(R Z6311 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3342,(R Z7024 u70 70),Z3342,Z3342⟩⟩,⟨⟨Z917,Z5113,Z917,Z917⟩,⟨Z2019,Z5777,Z2019,Z2019⟩,⟨(R u49 Z2707 49),(R Z6624 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7171,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3875,Z7596,Z164⟩,⟨(R u28 Z1396 28),(R Z5267 u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨(R u63 Z3024 63),(R Z6777 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,Z4710,(R Z7806 u118 118),Z491⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2366 38),Z6136,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3237 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4879,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1859,Z5705,Z1859,Z1859⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7047 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z980,Z5154,Z980,Z980⟩,⟨Z2040,(R Z5822 u106 106),Z2040,Z2040⟩,⟨(R u127 Z2834 127),Z6655,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R Z7224 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5189,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2122,(R Z5843 u106 106),Z2122,Z2122⟩,⟨(R u88 Z2903 88),(R Z6702 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4194 u84 84),Z7738,(R u15 Z305 15)⟩,⟨Z1465,(R Z5299 u84 84),Z1465,Z1465⟩,⟨Z2274,(R Z6024 u118 118),Z2274,Z2274⟩,⟨Z3105,Z6845,Z3105,Z3105⟩⟩,⟨⟨(R u28 (R u12 Z577 12) 28),(R Z4783 u84 84),(R Z7838 u118 118),(R u28 (R u12 Z577 12) 28)⟩,⟨Z1789,(R Z5571 u106 106),Z1789,Z1789⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6992 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,Z4899,Z758,Z758⟩,⟨(R Z1920 u102 102),Z5738,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6563 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7132,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7330 u118 118),(R u1 Z43 1)⟩,⟨Z1287,(R (R Z5228 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2147,Z5861,Z2147,Z2147⟩,⟨(R u113 Z2956 113),(R Z6728 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4342 u106 106),Z7760,(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5429,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2329,(R Z6071 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4822,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,(R Z5601 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R Z7010 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z811,Z5090,Z811,Z811⟩,⟨(R u38 Z1939 38),Z5764,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2684,(R Z6596 u118 118),Z2684,Z2684⟩,⟨Z3560,Z7158,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,Z7396,(R u65 Z118 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5248 u84 84),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2217,Z5939,Z2217,Z2217⟩,⟨Z2995,(R Z6755 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z447 65),Z4630,Z7784,(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2353 38),(R (R Z6094 u70 70) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3203 u30 30),(R (R Z6884 u70 70) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),Z4858,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨(R u113 Z2536 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R Z7028 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z941,Z5138,Z941,Z941⟩,⟨(R Z2027 u104 104),Z5781,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6634 u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3637,(R (R Z7181 u82 82) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3880,Z7602,(R Z189 u76 76)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5273 u84 84),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u12 Z2246 12),Z5995,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u127 Z3051 127),(R Z6787 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4754,(R Z7819 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2378,(R Z6143 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3244 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4883 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),Z5713,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2570 113),Z6539,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3436,(R (R Z7051 u82 82) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u28 Z990 28),Z5166,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u38 Z2044 38),Z5826,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R (R Z7250 u82 82) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R (R Z7281 u82 82) u118 118),(R u65 Z28 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5211 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5847 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2917 49),(R Z6711 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4209 u84 84),(R Z7746 u118 118),(R u15 Z320 15)⟩,⟨(R u94 Z1480 94),(R Z5305 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6032 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3114,Z6850,Z3114,Z3114⟩⟩,⟨⟨(R u28 (R u12 Z582 12) 28),Z4809,Z7843,(R u28 (R u12 Z582 12) 28)⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨Z2475,(R (R Z6207 u82 82) u104 104),Z2475,Z2475⟩,⟨(R u63 Z3269 63),(R Z6996 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5058 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1926 38),Z5742,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2665,Z6571,Z2665,Z2665⟩,⟨Z3503,Z7136,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,Z7359,(R u65 Z65 65)⟩,⟨(R u28 Z1292 28),(R Z5234 u84 84),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨Z2971,Z6732,Z2971,Z2971⟩⟩,⟨⟨(R u88 Z396 88),Z4377,(R Z7764 u118 118),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5462,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2339,(R (R Z6076 u70 70) u104 104),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6871,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4827,Z671,Z671⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,⟨(R u49 Z2521 49),(R Z6268 u104 104),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3316,(R (R Z7016 u70 70) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5100,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1943 38),(R Z5768 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2694,Z6608,Z2694,Z2694⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R (R Z7454 u85 85) u104 104),(R u65 Z129 65)⟩,⟨Z1381,(R Z5258 u84 84),Z1381,Z1381⟩,⟨Z2224,(R Z5956 u70 70),Z2224,Z2224⟩,⟨Z3009,(R Z6760 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z459,Z4646,(R Z7792 u118 118),Z459⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R u38 Z2357 38),(R Z6099 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,(R (R Z6894 u70 70) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u94 Z716 94),Z4863,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1844,Z5653,Z1844,Z1844⟩,⟨Z2541,Z6414,Z2541,Z2541⟩,⟨Z3392,(R (R Z7032 u70 70) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z966 u84 84),Z5143,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2032 38),Z5785,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2775 u22 22),(R Z6640 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,(R (R Z7186 u82 82) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3886,(R Z7612 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u28 Z1405 28),(R (R Z5285 u84 84) u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2253,(R Z6003 u104 104),Z2253,Z2253⟩,⟨(R u127 Z3062 127),Z6809,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4762,(R Z7823 u104 104),Z512⟩,⟨Z1754,Z5546,Z1754,Z1754⟩,⟨(R (R Z2396 u102 102) u106 106),Z6155,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4887 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1870 u104 104),(R Z5725 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2596 49),(R Z6543 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,(R Z7061 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z1141,(R Z5173 u106 106),Z1141,Z1141⟩,⟨Z2048,Z5831,Z2048,Z2048⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R (R Z7255 u82 82) u118 118),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31976 ok31976)
