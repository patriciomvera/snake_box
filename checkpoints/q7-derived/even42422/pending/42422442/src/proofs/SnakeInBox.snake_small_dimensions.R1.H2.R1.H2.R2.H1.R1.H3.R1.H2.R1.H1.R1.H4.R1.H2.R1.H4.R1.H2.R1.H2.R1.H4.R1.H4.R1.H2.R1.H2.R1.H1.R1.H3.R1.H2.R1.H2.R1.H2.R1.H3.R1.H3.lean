import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s19913 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963886881576763476) (lf 155653) (lf 155653)) (node (lf 3825524745) (lf 1107970729612066824) (lf 3825524745) (lf 3825524745)) (node (lf 5839167571) (lf 7305793448880598712356) (lf 5839167571) (lf 5839167571)) (lf 8658083937)) (node (node (lf 13490004103) (lf 819740897712635932) (lf 13490004103) (lf 13490004103)) (node (lf 93694038668630720082395158) (lf 101165472350264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679963) (lf 1044936277210497080) (lf 679963) (lf 679963)) (lf 3506491)) (node (node (lf 117110136348821) (lf 524332) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 7305739390291907379208) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3342711)) (node (node (lf 253979) (lf 116560447045686) (lf 253979) (lf 253979)) (node (lf 57730333745221) (lf 8707601871202370748430) (lf 57730333745221) (lf 57730333745221)) (lf 1958121) (lf 112161125400620))) (node (node (node (lf 1597587) (lf 7526983234382605828120) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 936833944174329870) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400518164) (lf 8560226089090658467876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178761)) (node (node (lf 10537246859) (lf 963856087936139292) (lf 10537246859) (lf 10537246859)) (node (lf 9076626847213796245654) (lf 936857584546742342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 9076861041537218084932) (lf 6510321741) (lf 6510321741)) (lf 3293511)) (node (node (lf 100615582834835) (lf 100059853537326) (lf 100615582834835) (lf 100615582834835)) (node (lf 565315) (lf 891787501600555016) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3506559)) (node (node (lf 34636696838159) (lf 14362001472) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107132035209) (lf 675621313871790100) (lf 128107132035209) (lf 128107132035209)) (lf 13724904574675183108148) (lf 918833285130903604))) (node (node (node (lf 10000375941) (lf 810731500105793560) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 882790749182656534) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1062939680603734052) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 1171593) (lf 1008893184392396830) (lf 1171593) (lf 1171593)) (node (lf 12416622745) (lf 1099005862830047336) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 1071986461069115480) (lf 6376054815) (lf 6376054815)) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 17046683694) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 117111747289221) (lf 6051207673089068548108) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527) (lf 963853888912908312)) (node (node (lf 6510092313) (lf 7896161338824648720460) (lf 6510092313) (lf 6510092313)) (node (lf 100344827939109294114947140) (lf 8560027923010472411158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577781975) (lf 117653516083264))) (node (node (node (lf 4764917767) (lf 7822338305145354944536) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447589) (lf 1044925283906158628) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 9076861025044543668262) (lf 48934106603593) (lf 48934106603593)) (lf 3457325)) (node (node (lf 83418980732527781374738436) (lf 117658348077086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2056383) (lf 6789140484234552836104) (lf 2056383) (lf 2056383)) (lf 15101313244) (lf 3228003)) (node (node (lf 48932092846101) (lf 8265060178308352278580) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466154191170060422) (lf 936825694213242892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943787) (lf 810734798842003486)) (node (node (lf 125355399856260) (lf 698136016694919176) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898083468) (lf 7231871364596804927524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2089211) (lf 954875284275494988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923975214694486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 747682759690207244) (lf 7046897701) (lf 7046897701)) (node (lf 16309215443) (lf 8707745998485074772004) (lf 16309215443) (lf 16309215443)) (lf 3162371)) (node (node (lf 13490135177) (lf 1144000075715149852) (lf 13490135177) (lf 13490135177)) (node (lf 93696104730989123407757334) (lf 101165472677944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 1107986671993798712) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 1237015) (lf 1008916274136809516) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 8707691939896383438856) (lf 8523358271) (lf 8523358271)) (lf 7315726437) (lf 3375485)) (node (node (lf 1269907) (lf 8265096208204882935862) (lf 1269907) (lf 1269907)) (node (lf 48933703852041) (lf 8560117990604973473806) (lf 48933703852041) (lf 48933703852041)) (lf 1908945) (lf 116553870237740))) (node (node (node (lf 1409359877) (lf 83565971079192) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 1098963530759962638) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134705007206597) (lf 9076734923155465437220) (lf 134705007206597) (lf 134705007206597)) (lf 3178765)) (node (node (lf 13758472325) (lf 112160655638556) (lf 13758472325) (lf 13758472325)) (node (lf 35737953558581) (lf 1130531063107223622) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 1044943972181147718) (lf 6241755165) (lf 6241755165)) (lf 3490125)) (node (node (lf 118208171548823) (lf 112155286831150) (lf 118208171548823) (lf 118208171548823)) (node (lf 1614019) (lf 1044909887320686600) (lf 1614019) (lf 1614019)) (lf 7986815079) (lf 734173610880778264)) (node (node (lf 999903581552459926) (lf 1008922871206674496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044945627757707400) (lf 7674584206371291693076) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547829) (lf 1144013269854871604))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1098963531296833558) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 828753596807315494) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3440927)) (node (node (lf 114358739894408) (lf 810734798640676894) (lf 114358739894408) (lf 114358739894408)) (node (lf 516139) (lf 1099008061853302892) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 134149009473624) (lf 17114587351) (lf 17114587351)) (lf 3277145)) (node (node (lf 1677910037) (lf 1008923970718318638) (lf 1677910037) (lf 1677910037)) (node (lf 8412670170696942895236) (lf 7305649320498383061004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 1143997876692082712)) (node (node (lf 319523) (lf 9371909871923351961676) (lf 319523) (lf 319523)) (node (lf 100344827939109294114897932) (lf 8560117995003019984918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204310192311) (lf 123158389325888))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 828753601303609382) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 7674728341350577111096) (lf 53332287332425) (lf 53332287332425)) (lf 3457327)) (node (node (lf 99516071190675) (lf 8265105202209998159902) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548349) (lf 8560027915313891016712) (lf 1548349) (lf 1548349)) (lf 843877) (lf 3309929)) (node (node (lf 84122774184073) (lf 9371954894725486215220) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933166964805) (lf 1044912087954685964) (lf 48933166964805) (lf 48933166964805)) (lf 7315693613) (lf 918821190502998046)) (node (node (lf 3691372583) (lf 747682759421771784) (lf 3691372583) (lf 3691372583)) (node (lf 1513262256791060552) (lf 8560036937906308562980) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1711438234930479164) (lf 1008918479804039244)))) (node (node (node (node (lf 1335429) (lf 702645109048705048) (lf 1335429) (lf 1335429)) (node (lf 1333122668064718884) (lf 1062934733606715404) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 64327403610181) (lf 891802892078989348) (lf 64327403610181) (lf 64327403610181)) (lf 3260675)) (node (node (lf 11476770955) (lf 98966515908636) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 107758045659163) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 891820486949388356) (lf 1827019) (lf 1827019)) (lf 3227973)) (node (node (lf 30238650327059) (lf 15033172012) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243487) (lf 882780299661443080) (lf 4228243487) (lf 4228243487)) (lf 7852564549) (lf 3473789)) (node (node (lf 85837127663780156267462668) (lf 13422362688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147973) (lf 936826793724870670) (lf 128106595147973) (lf 128106595147973)) (lf 16443662547) (lf 123151745310764))) (node (node (node (lf 2483134469) (lf 819738698689396760) (lf 2483134469) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 882790749048438804) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1098999269653364932) (lf 1071946878650351652) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326221)) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 1130531063778312272) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 1044949469739286608) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 100615985488019) (lf 139646432968750) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 9003056017858387312648) (lf 1613893) (lf 1613893)) (lf 7449927751) (lf 89620398735384)) (node (node (lf 4362330141) (lf 112163608428616) (lf 4362330141) (lf 4362330141)) (node (lf 13758980235) (lf 936830094944108564) (lf 13758980235) (lf 13758980235)) (lf 69826975031351) (lf 1008906378532118582))) (node (node (node (lf 1006706695) (lf 10201071640) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 828752495148040219) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 891803994274971686) (lf 135804116066455) (lf 135804116066455)) (lf 3227943)) (node (node (lf 12013707411) (lf 918821190502973470) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 6789032397843495747592) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1071986462277091436) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 1677910025) (lf 100067638165556) (lf 1677910025) (lf 1677910025)) (node (lf 12027664485213765386246) (lf 9002749775282748817420) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1908967) (lf 107212853215260)) (node (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 891795195497594902) (lf 114912724033677) (lf 114912724033677)) (lf 16577798329) (lf 13423108168))) (node (node (node (lf 13355835527) (lf 8265096191712208519192) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 91269867700262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438565960) (lf 7674737348549831868472) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506485)) (node (node (lf 86321931657349) (lf 98960341893164) (lf 86321931657349) (lf 86321931657349)) (node (lf 532541) (lf 6789149491433807593480) (lf 532541) (lf 532541)) (lf 1892581) (lf 3285391)) (node (node (lf 828746454143238280) (lf 1144014369366474806) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729796874311) (lf 6051207674188580175886) (lf 57729796874311) (lf 57729796874311)) (lf 15906676941) (lf 954849988058832926)) (node (node (lf 100066766635142) (lf 1130512367248523272) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791060552) (lf 747687706687225892) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2089087) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 711652306961285144) (lf 1335431) (lf 1335431)) (node (lf 7181017131) (lf 738675560569667598) (lf 7181017131) (lf 7181017131)) (node (lf 102762974726248130400632900) (lf 9002902910864219226148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 8264961085922410414108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 1071964473856475204) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 1044942872669519940) (lf 1663131) (lf 1663131)) (lf 3162439)) (node (node (lf 84023517546404981246148614) (lf 1144031961552699436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325151) (lf 7674737322161552801800) (lf 17114325151) (lf 17114325151)) (lf 16443613413) (lf 3383707)) (node (node (lf 990895282651873428) (lf 963882476215304256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128106595147913) (lf 1062927584633487374) (lf 128106595147913) (lf 128106595147913)) (lf 2007157) (lf 1597486))) (node (node (node (lf 9463472261) (lf 954846689523777560) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 1098963531162615828) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 9076843009546522525732) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326223)) (node (node (lf 10671480971) (lf 8265105201110486532124) (lf 10671480971) (lf 10671480971)) (node (lf 4362543129) (lf 129752774836312) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 9076861048134287851600) (lf 6510338135) (lf 6510338135)) (lf 3490133)) (node (node (lf 118209782210711) (lf 1144026463994478638) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681079912863791333380) (lf 1071931486695702536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040927463) (lf 918817891968114712)) (node (node (lf 6510092319) (lf 8265096218100487585864) (lf 6510092319) (lf 6510092319)) (node (lf 59928820162629) (lf 7231862349700968775702) (lf 59928820162629) (lf 59928820162629)) (lf 16577880279) (lf 548928))) (node (node (node (lf 1543626759) (lf 7822320290746845429784) (lf 1543626759) (lf 1543626759)) (node (lf 93089501971846011145191444) (lf 891802896575283236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108003719927611542) (lf 91268055760934) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457321)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 5534689829625983565832) (lf 2056381) (lf 2056381)) (lf 8657838169) (lf 3490145)) (node (node (lf 48932092846103) (lf 963869282075672628) (lf 48932092846103) (lf 48932092846103)) (node (lf 118210990497927) (lf 747674512547692556) (lf 118210990497927) (lf 118210990497927)) (lf 7449976939) (lf 963856087935901724)) (node (node (lf 3557138469) (lf 8265105231896812109908) (lf 3557138469) (lf 3557138469)) (node (lf 8117504253868195217548) (lf 936831194455736342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16510779576) (lf 13691543628))) (node (node (node (lf 1122313) (lf 711654507326717980) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 1071947981182058534) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 8707800052675719594040) (lf 778333) (lf 778333)) (lf 3359035)) (node (node (lf 117108257235077) (lf 12214255660) (lf 117108257235077) (lf 117108257235077)) (node (lf 499757) (lf 8707610875103090622472) (lf 499757) (lf 499757)) (lf 1876131) (lf 3211639)) (node (node (lf 101165338640520) (lf 112162400469046) (lf 101165338640520) (lf 101165338640520)) (node (lf 57729259986953) (lf 7305649321597894688782) (lf 57729259986953) (lf 57729259986953)) (lf 17114718443) (lf 1008893184392585246)) (node (node (lf 1035927981061849222) (lf 1044920334828765192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712333) (lf 828752497295687716) (lf 1712333) (lf 1712333)) (lf 1148555360443678942) (lf 15033983072))))) (node (node (node (node (node (lf 155659) (lf 1008922871206674499) (lf 155659) (lf 155659)) (node (lf 7046897703) (lf 698139315498287116) (lf 7046897703) (lf 7046897703)) (node (lf 14430150867) (lf 7674728330355460833316) (lf 14430150867) (lf 14430150867)) (lf 8658083905)) (node (node (lf 110511187370119) (lf 85766202294300) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104730989123407855654) (lf 1044936279022436408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765570287955020955674) (lf 9076861034940148318264) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 117653516058668) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592311) (lf 7674674271766769500168) (lf 4362592311) (lf 4362592311)) (lf 1925283) (lf 3449251)) (node (node (lf 221195) (lf 117659958689846) (lf 221195) (lf 221195)) (node (lf 48933166948361) (lf 9002749776382260445198) (lf 48933166948361) (lf 48933166948361)) (lf 1958097) (lf 1335340))) (node (node (node (lf 7158066364012550996100) (lf 86871619387416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 85221681332238) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134704470319301) (lf 8707800041680603316260) (lf 134704470319301) (lf 134704470319301)) (lf 3211529)) (node (node (lf 13758472331) (lf 1008892084880932892) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 1130517868967493702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 936857580050448454) (lf 794717) (lf 794717)) (lf 3342663)) (node (node (lf 118207768879251) (lf 12214255662) (lf 118207768879251) (lf 118207768879251)) (node (lf 581699) (lf 936823495189987336) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3539327)) (node (node (lf 86441664369572064459407374) (lf 15033172032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044949476249747652) (lf 6125057704176870785044) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662549) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 7379508360984463310872) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 85222218203158) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1071946879858491428) (lf 65426915254295) (lf 65426915254295)) (lf 3326231)) (node (node (lf 1155209) (lf 918821190502826014) (lf 1155209) (lf 1155209)) (node (lf 101717040857240) (lf 1108013062084804712) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101321431) (lf 1108015258624950360) (lf 15101321431) (lf 15101321431)) (lf 3178841)) (node (node (lf 7896026205551489900678) (lf 963886874261880878) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8412670172896167502018) (lf 6125057699778824273932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 1008895936929988632)) (node (node (lf 1297089471254331416) (lf 8265096220299510841420) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 100344237589254090412032012) (lf 8707601875600417259542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577650871) (lf 117660831105088))) (node (node (node (lf 4765048839) (lf 7896125281440327368728) (lf 4765048839) (lf 4765048839)) (node (lf 101716973625493) (lf 1062939679260966939) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 1062940780115361830) (lf 48934106603545) (lf 48934106603545)) (lf 3506477)) (node (node (lf 83418980840614172431630340) (lf 123155906297886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 7305649318299359805448) (lf 1466539) (lf 1466539)) (lf 123709958095056) (lf 3342691)) (node (node (lf 5972893705) (lf 117659824472116) (lf 5972893705) (lf 5972893705)) (node (lf 1035945575395639430) (lf 936825696897597452) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9224444023324234301610) (lf 89620801388574)) (node (node (lf 1026919682161262724) (lf 698139315229851656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712209) (lf 7305658340891777351716) (lf 1712209) (lf 1712209)) (lf 2056435) (lf 963882476215304259)))) (node (node (node (node (lf 1106053) (lf 1008923977362178134) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 828747552983023628) (lf 7046733833) (lf 7046733833)) (node (lf 14430134419) (lf 9002893903664964468772) (lf 14430134419) (lf 14430134419)) (lf 3187075)) (node (node (lf 900803497552822404) (lf 10469359644) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101717107957927) (lf 138001058365496) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 7674737355146901635140) (lf 2056413) (lf 2056413)) (lf 3522881)) (node (node (lf 30238650343447) (lf 1008918473160097836) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 828737106817253384) (lf 4228309039) (lf 4228309039)) (lf 7852597349) (lf 3391869)) (node (node (lf 1269899) (lf 8265105215404137693238) (lf 1269899) (lf 1269899)) (node (lf 57729796874249) (lf 7674737325460087685134) (lf 57729796874249) (lf 57729796874249)) (lf 130857723298000) (lf 117653515894819))) (node (node (node (lf 2483101701) (lf 10200907800) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 698140415546802196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510330671253) (lf 936838891037130788) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 13758603405) (lf 8265060165114212745244) (lf 13758603405) (lf 13758603405)) (node (lf 3825655861) (lf 1062958374113345606) (lf 3825655861) (lf 3825655861)) (node (lf 761885) (lf 108860241805382) (lf 761885) (lf 761885)) (lf 3178833)) (node (node (lf 100615582834823) (lf 524334) (lf 100615582834823) (lf 100615582834823)) (node (lf 1630403) (lf 1062924286098604040) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 711652308504789016)) (node (node (lf 999903581552459918) (lf 1008923970718318656) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1044949476249747592) (lf 738671708655091732) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443416757) (lf 100060054945846))) (node (node (node (lf 13221798021) (lf 7896026202248525037592) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 1107970730551590934) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 8560118003799113007142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178785)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (node (lf 516123) (lf 1108015261108060268) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 9076861061328427384936) (lf 14967038111) (lf 14967038111)) (lf 3342681)) (node (node (lf 13745439023113) (lf 1144031961552699438) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 7674584201973245181964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 878288799225069596)) (node (node (lf 352291) (lf 9371954907919625748556) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 828744803398647830) (lf 130305886871749) (lf 130305886871749)) (lf 9372058511608756486326) (lf 139648916504640))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 882796796832153638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 8560172056890246201400) (lf 53332287332377) (lf 53332287332377)) (lf 3375413)) (node (node (lf 117108257235091) (lf 9371954882630858309662) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362575925) (lf 8707601867903835865096) (lf 4362575925) (lf 4362575925)) (lf 876645) (lf 3178861)) (node (node (lf 101715094462613) (lf 12214337590) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729259987013) (lf 9076861010750892507148) (lf 57729259987013) (lf 57729259987013)) (lf 7315497005) (lf 10940039198)) (node (node (lf 6912598055) (lf 828747552714588168) (lf 6912598055) (lf 6912598055)) (node (lf 184723389907016) (lf 8707610890496253411364) (lf 184723389907016) (lf 184723389907016)) (lf 1711438234930348092) (lf 1144026463994478659)))) (node (node (node (node (lf 1597573) (lf 7379400274593406222360) (lf 1597573) (lf 1597573)) (node (lf 1333122668064718856) (lf 1098963530625744908) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 48933972254741) (lf 8560181053094384680996) (lf 48933972254741) (lf 48933972254741)) (lf 3285391)) (node (node (lf 13624254603) (lf 7527091322972686172188) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 107762542116932) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 936856480538820676) (lf 1826971) (lf 1826971)) (lf 3260741)) (node (node (lf 47832447049751) (lf 17046683692) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 8560172030501967134728) (lf 8523341871) (lf 8523341871)) (lf 16443580645) (lf 3506557)) (node (node (lf 103914386137229) (lf 1008916274136809536) (lf 103914386137229) (lf 103914386137229)) (node (lf 110514274869385) (lf 8560226076996030562318) (lf 110514274869385) (lf 110514274869385)) (lf 16577880275) (lf 139646432993324))) (node (node (node (lf 4630618117) (lf 83567179055128) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 85222083985428) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 990909030104334484) (lf 90168544133156) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162383)) (node (node (lf 1215988393071165446) (lf 123155772080156) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3825655833) (lf 1062963871671484496) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 1062963868517204048) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 118208171532435) (lf 1008916274136809518) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 1044909888931430408) (lf 46734412161093) (lf 46734412161093)) (lf 7986798663) (lf 83567380529176)) (node (node (lf 6509813789) (lf 8265060189303468556360) (lf 6509813789) (lf 6509813789)) (node (lf 1053954476615417994) (lf 9076861015148939018260) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13798732086116386390102) (lf 109955995164736))) (node (node (node (lf 1543577607) (lf 963853888912883736) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 828752501791981604) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 936839990548758566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260711)) (node (node (lf 12013723795) (lf 10603724830) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 6051171642093026263048) (lf 1548467) (lf 1548467)) (node (lf 6510338137) (lf 9076897092324469669996) (lf 6510338137) (lf 6510338137)) (lf 3490139)) (node (node (lf 5972893719) (lf 8264961099116549947444) (lf 5972893719) (lf 5972893719)) (node (lf 12027736542807803314182) (lf 9076536751577721241612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638257865) (lf 10940022812)) (node (node (lf 1400995) (lf 123159664394326) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 8560181045397803286550) (lf 130306960629957) (lf 130306960629957)) (lf 16443580601) (lf 13423370312))) (node (node (node (lf 11208417415) (lf 8265105198911463276568) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 1044926383417786406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 8560181064089500958776) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522869)) (node (node (lf 99516339658901) (lf 12080021548) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 7674593206973476683784) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3482023)) (node (node (lf 84122707067016) (lf 109963377180726) (lf 84122707067016) (lf 84122707067016)) (node (lf 44535120453641) (lf 6125057700878335901710) (lf 44535120453641) (lf 44535120453641)) (lf 130307833233612) (lf 963857187447529502)) (node (node (lf 126456052375714) (lf 936833943771676680) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027432137) (lf 7231952429390097743908) (lf 14027432137) (lf 14027432137)) (lf 70927023792239) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 711652307095502872) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 828747553117241358) (lf 7181033515) (lf 7181033515)) (node (lf 102762089264516544363790356) (lf 9076689887159191650340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3449251)) (node (node (lf 1155085) (lf 9371765730346996776988) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1098986071620747332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1062957271447437380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211591)) (node (node (lf 84023517546408279848181766) (lf 1144037459110920236) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650796011678) (lf 891787498916200456) (lf 139650796011678) (lf 139650796011678)) (lf 15906676933) (lf 3408255)) (node (node (lf 990895282651873420) (lf 1008918473160097856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107132035269) (lf 9076861011850404134926) (lf 128107132035269) (lf 128107132035269)) (lf 7852679221) (lf 123151745138723))) (node (node (node (lf 10000343173) (lf 963853888912736280) (lf 10000343173) (lf 10000343173)) (node (lf 7717953587) (lf 1107970730417373204) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 1044925282094219300) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 10671480967) (lf 9371954881531346681884) (lf 10671480967) (lf 10671480967)) (node (lf 101717107974297) (lf 134150821412952) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523620447) (lf 1071971069114302544) (lf 8523620447) (lf 8523620447)) (lf 3539285)) (node (node (lf 6715326495144419672198) (lf 14227767342) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681115941660810297348) (lf 6051171644292049518604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798375) (lf 10201096216)) (node (node (lf 4362313753) (lf 9371954905720602493000) (lf 4362313753) (lf 4362313753)) (node (lf 44535388872717) (lf 7305649325995941199894) (lf 44535388872717) (lf 44535388872717)) (lf 17114783975) (lf 1597504))) (node (node (node (lf 2617368583) (lf 7896107267041817853976) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 1130512369127571492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 8707908129171172032550) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375405)) (node (node (lf 29139004497941) (lf 112160789856286) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 666607517547266056) (lf 1564851) (lf 1564851)) (lf 8657838161) (lf 3514795)) (node (node (lf 1677893641) (lf 1008905279020466228) (lf 1677893641) (lf 1677893641)) (node (lf 1035945575462789314) (lf 828739305840508940) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726091) (lf 1008895937198424092)) (node (node (lf 88255274414894044026257412) (lf 9371954912317672259668) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707800064226900869260) (lf 1044917583902081046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 135256306679992) (lf 13690830915))) (node (node (node (lf 4899151881) (lf 7526983236581629083676) (lf 4899151881) (lf 4899151881)) (node (lf 65424767508503) (lf 1098969578946330662) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 936849886153408568) (lf 761931) (lf 761931)) (lf 3391803)) (node (node (lf 117110136316053) (lf 963870381587218476) (lf 117110136316053) (lf 117110136316053)) (node (lf 499741) (lf 9002758780282980319240) (lf 499741) (lf 499741)) (lf 1925351) (lf 3252619)) (node (node (lf 101165338624136) (lf 7896125297933001785398) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933703852101) (lf 7674584203072756809742) (lf 48933703852101) (lf 48933703852101)) (lf 17114718439) (lf 1008913529518686238)) (node (node (lf 3825524773) (lf 1130531058946473992) (lf 3825524773) (lf 3825524773)) (node (lf 15101206729) (lf 8560118002699601379364) (lf 15101206729) (lf 15101206729)) (lf 1148555360443678910) (lf 17046683715))))) (node (node (node (node (node (lf 286739) (lf 1008922877850550356) (lf 286739) (lf 286739)) (node (lf 7046750217) (lf 738667307118845964) (lf 7046750217) (lf 7046750217)) (node (lf 16309199059) (lf 882795692824231972) (lf 16309199059) (lf 16309199059)) (lf 70927023611969)) (node (node (lf 10268778629) (lf 10469343260) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123407855638) (lf 1062950677531951160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1062950675720011832) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 7822122132367603810436) (lf 123151745286188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592303) (lf 828737104132898824) (lf 4362592303) (lf 4362592303)) (lf 8929278100447367282850) (lf 3187075)) (node (node (lf 1286299) (lf 123157516910646) (lf 1286299) (lf 1286299)) (node (lf 57729259970569) (lf 9076536752677232869390) (lf 57729259970569) (lf 57729259970569)) (lf 1941737) (lf 548908))) (node (node (node (lf 1089541) (lf 7895918115857467949080) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059428) (lf 1044920335231418382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 117112149942421) (lf 8781587017975575740452) (lf 117112149942421) (lf 117112149942421)) (lf 3260681)) (node (node (lf 112710479093899) (lf 109961632350236) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 108862053744710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761941) (lf 8560226107782356140102) (lf 761941) (lf 761941)) (lf 3375437)) (node (node (lf 87421443301511) (lf 954863182198259758) (lf 87421443301511) (lf 87421443301511)) (node (lf 614467) (lf 8560226073697495678984) (lf 614467) (lf 614467)) (lf 1892455) (lf 734172511369134104)) (node (node (lf 855771350710796430) (lf 17046683712) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 936859236700815496) (lf 7231862348601457147924) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443662517) (lf 963869282075697204))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 1044920335768289302) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 7231952430489609371686) (lf 65426780905495) (lf 65426780905495)) (lf 3375389)) (node (node (lf 1712269) (lf 10603577374) (lf 1712269) (lf 1712269)) (node (lf 499755) (lf 127553751744616) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 129750962896984) (lf 17114603743) (lf 17114603743)) (lf 3211609)) (node (node (lf 7896026205551422750854) (lf 1008922871206674478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7822338331541218279556) (lf 6789140486433576091660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 1008889885857701912)) (node (node (lf 1297089473536049176) (lf 9371900864724097204300) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 100344827885064449117683724) (lf 8781388851895389683734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140204310421687) (lf 123156241842240))) (node (node (node (lf 9597689991) (lf 8265060162915189489688) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 1062939682415673380) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 1071947979370119206) (lf 53332287348809) (lf 53332287348809)) (lf 3359023)) (node (node (lf 83418980840616371656237060) (lf 7896161313535881281566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466523) (lf 7674584199774221926408) (lf 1466523) (lf 1466523)) (lf 15101313232) (lf 3178857)) (node (node (lf 5973155865) (lf 123157382692916) (lf 5973155865) (lf 5973155865)) (node (lf 1646665) (lf 1062926485121859596) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 86865915412510)) (node (node (lf 1026919682161262724) (lf 698140414741495816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750395977) (lf 7674593222366639472676) (lf 53331750395977) (lf 53331750395977)) (lf 2056427) (lf 1008918477656555596)))) (node (node (node (node (lf 1138821) (lf 1144037461594194016) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 882790748511567884) (lf 7046897673) (lf 7046897673)) (node (lf 1744981) (lf 9076680879959936892964) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 1006739467) (lf 1008892084880785436) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 891820488761327684) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810587) (lf 891820484265033796) (lf 1810587) (lf 1810587)) (lf 3178821)) (node (node (lf 47830836387863) (lf 14227767340) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 7305793433487435923464) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 3416479)) (node (node (lf 1286173) (lf 9371909859828724056118) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 891790797451083790) (lf 57730333745161) (lf 57730333745161)) (lf 7986913395) (lf 117653516083244))) (node (node (node (lf 4630585349) (lf 963853888912719896) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 738675560972320788) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 134705007206549) (lf 1044925280483475492) (lf 134705007206549) (lf 134705007206549)) (lf 3244301)) (node (node (lf 112710479093893) (lf 9371864809538799108124) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813337) (lf 1071965573368102982) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 1044943973791891526) (lf 15101305045) (lf 15101305045)) (lf 3244369)) (node (node (lf 118207768879239) (lf 117653516058670) (lf 118207768879239) (lf 118207768879239)) (node (lf 1663171) (lf 74775381344264) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 878288798956634136)) (node (node (lf 8191210140077751713934) (lf 1144031961552699456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1044949476249731208) (lf 8560027921910960783380) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1103514964915290292) (lf 13087719478))) (node (node (node (lf 7231862348606289805445) (lf 8264961083723387158552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 747687700647411739) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 8707691956389057855526) (lf 135804653068487) (lf 135804653068487)) (lf 3277089)) (node (node (lf 1543675923) (lf 8264952079822667284510) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 1130538762238869612) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 1062977063999078504) (lf 17114587295) (lf 17114587295)) (lf 3359067)) (node (node (lf 31337759301653) (lf 1144037459110920238) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630279) (lf 738667310608580620) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 810737553593761820)) (node (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 882787996242837526) (lf 112713566560397) (lf 112713566560397)) (lf 16577896681) (lf 139646432993344))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 891803996086911014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 8707746009480191049784) (lf 48933972287513) (lf 48933972287513)) (lf 3391797)) (node (node (lf 99516339626131) (lf 376876) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575917) (lf 9002749773083725561864) (lf 4362575917) (lf 4362575917)) (lf 942181) (lf 3342701)) (node (node (lf 101715094462601) (lf 963870381587300406) (lf 101715094462601) (lf 101715094462601)) (node (lf 40136939708425) (lf 1071933685718958092) (lf 40136939708425) (lf 40136939708425)) (lf 13429720636300764741676) (lf 10603749406)) (node (node (lf 56628540203047) (lf 882790748243132424) (lf 56628540203047) (lf 56628540203047)) (node (lf 184724396580940) (lf 9002758795676143108132) (lf 184724396580940) (lf 184724396580940)) (lf 1711438234393477180) (lf 14227767363)))) (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1107970729880502284) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610133) (lf 8707755005684329529380) (lf 64327403610133) (lf 64327403610133)) (lf 3318163)) (node (node (lf 11476787339) (lf 100066027552796) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669463) (lf 1044942876092203076) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 8560226106682844512324) (lf 1728715) (lf 1728715)) (lf 3293509)) (node (node (lf 84022336846697872777953286) (lf 1008922871206674476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292319) (lf 8707745983091911983112) (lf 12819292319) (lf 12819292319)) (lf 15638241477) (lf 3539325)) (node (node (lf 846763051944411276) (lf 13690830912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128107132035271) (lf 936826796409225230) (lf 128107132035271) (lf 128107132035271)) (lf 16577880243) (lf 4496818222))) (node (node (node (lf 4630683653) (lf 918817891967942680) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 1044920335634071572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269653364884) (lf 8707908128071660404772) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303)) (node (node (lf 1215997189164187654) (lf 139648446742556) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362543157) (lf 1071971070926241872) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 114357799944272) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 100615985488007) (lf 13690830894) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115943860034904130) (lf 9076861008551869251592) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7986798631) (lf 107212584779800)) (node (node (lf 4362330137) (lf 117661166649416) (lf 4362330137) (lf 4362330137)) (node (lf 1679437) (lf 6125057705276382412822) (lf 1679437) (lf 1679437)) (lf 13798700558169410289718) (lf 112155286855744))) (node (node (node (lf 2617319431) (lf 1008889885857677336) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 882795697320525860) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 1044926379995103270) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309863)) (node (node (lf 14161207443) (lf 963857187447767070) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 6789041405042750504968) (lf 1548459) (lf 1548459)) (node (lf 70925010280529) (lf 1108015259296120940) (lf 70925010280529) (lf 70925010280529)) (lf 3318163)) (node (node (lf 31337759301641) (lf 12080119860) (lf 31337759301641) (lf 31337759301641)) (node (lf 98531217821732469624815622) (lf 738667313292935180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908965) (lf 10469531676)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 936831191771381782) (lf 130305886822541) (lf 130305886822541)) (lf 16510779624) (lf 954873085252239432))) (node (node (node (lf 13355901063) (lf 9371954879332323426328) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 1062940778772611099) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 8707755016679445807160) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3359031)) (node (node (lf 117108525703317) (lf 1008905279020367916) (lf 117108525703317) (lf 117108525703317)) (node (lf 499765) (lf 747672310840082440) (lf 499765) (lf 499765)) (lf 1990885) (lf 3277173)) (node (node (lf 101165338640532) (lf 7896107283534492270646) (lf 101165338640532) (lf 101165338640532)) (node (lf 57730333745223) (lf 6789140487533087719438) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 963857187447791646)) (node (node (lf 126455045701766) (lf 1130517864806744072) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206733) (lf 7305739405685070168100) (lf 15101206733) (lf 15101206733)) (lf 14093889002893308837950) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 6641539518842936737816) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 882790748645785614) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762974726248130400632852) (lf 891802894763343908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 42334217805837) (lf 918820090991345692) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 1107993270875504708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 107760730177604) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 12080021550) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8657575993) (lf 8560181037701221892104) (lf 8657575993) (lf 8657575993)) (lf 15906676901) (lf 3441023)) (node (node (lf 1302559) (lf 1144026463994478656) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 1062927585975828494) (lf 114912455598217) (lf 114912455598217)) (lf 7852564533) (lf 123151745310766))) (node (node (node (lf 11074084997) (lf 1008889885857529880) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 738675561106538518) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 8781713118765142343716) (lf 52232775720983) (lf 52232775720983)) (lf 3277077)) (node (node (lf 86871016292486) (lf 86865713922078) (lf 86871016292486) (lf 86871016292486)) (node (lf 12416639157) (lf 1062977065811017832) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 1098992666878574672) (lf 6510338079) (lf 6510338079)) (lf 3359063)) (node (node (lf 7895918115861830975622) (lf 14362001454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 117111747322053) (lf 639588121490604044) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 13087473688)) (node (node (lf 6509797401) (lf 116561923440716) (lf 6509797401) (lf 6509797401)) (node (lf 59928820162573) (lf 7674584207470803320854) (lf 59928820162573) (lf 59928820162573)) (lf 17114783959) (lf 116553870237760))) (node (node (node (lf 4764852231) (lf 8265042148516679974936) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 936838892849070116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 9003056034351061729318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391789)) (node (node (lf 46732801155093) (lf 8265060166213724373022) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564843) (lf 675614716802023432) (lf 1564843) (lf 1564843)) (lf 106390194929471084095537232) (lf 3162467)) (node (node (lf 5972893717) (lf 8265042163909842763828) (lf 5972893717) (lf 5972893717)) (node (lf 963880284776317062) (lf 882782498684698636) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726059) (lf 1008913529384468508)) (node (node (lf 98967120789636) (lf 9371954913417183887446) (lf 98967120789636) (lf 98967120789636)) (node (lf 8707854109071898132620) (lf 9076861016248450646038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16510681272) (lf 13691805772))) (node (node (node (lf 9740205143286557491204) (lf 86871887822876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239992635415) (lf 882806692436803640) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 101163660410936) (lf 761883) (lf 761883)) (lf 3440955)) (node (node (lf 99516339626117) (lf 1008906378532012076) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 747672313524437000) (lf 12685058205) (lf 12685058205)) (lf 1892547) (lf 3277175)) (node (node (lf 1269787) (lf 8265060179407863906358) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 738668410120208398) (lf 57729796874309) (lf 57729796874309)) (lf 139654017663206) (lf 98960543219756)) (node (node (lf 2617548809) (lf 1062934733338279944) (lf 2617548809) (lf 2617548809)) (node (lf 1712329) (lf 8707691955289546227748) (lf 1712329) (lf 1712329)) (lf 1148555360443547838) (lf 17047249022))))) (node (node (node (node (node (lf 548883) (lf 1144030862041055299) (lf 548883) (lf 548883)) (node (lf 3825508361) (lf 738675560435449868) (lf 3825508361) (lf 3825508361)) (node (lf 14295916691) (lf 8560172045895129923620) (lf 14295916691) (lf 14295916691)) (lf 8657838145)) (node (node (lf 13490004101) (lf 1008892084880769052) (lf 13490004101) (lf 13490004101)) (node (lf 93696104703966975552176150) (lf 1071957876786708536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 1098979472739041336) (lf 1810643) (lf 1810643)) (lf 3408193)) (node (node (lf 7822230218758660702340) (lf 139646432968748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592287) (lf 8560117987306438590472) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 3219847)) (node (node (lf 1302683) (lf 7896161326730020814902) (lf 1302683) (lf 1302683)) (node (lf 57730333810761) (lf 738668412804562958) (lf 57730333810761) (lf 57730333810761)) (lf 1941713) (lf 1597484))) (node (node (node (lf 872488965) (lf 8264852997332330070040) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 1062934733740933134) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134704470319253) (lf 9002947946860493013028) (lf 134704470319253) (lf 134704470319253)) (lf 3326217)) (node (node (lf 10537246853) (lf 8265042150715703230492) (lf 10537246853) (lf 10537246853)) (node (lf 1515577) (lf 1044943975603830854) (lf 1515577) (lf 1515577)) (node (lf 761933) (lf 936857582734803014) (lf 761933) (lf 761933)) (lf 3457357)) (node (node (lf 100615985504407) (lf 1008906378532012078) (lf 100615985504407) (lf 100615985504407)) (node (lf 680003) (lf 936823497874341896) (lf 680003) (lf 680003)) (lf 7449944167) (lf 702645109250031640)) (node (node (lf 999886538786652302) (lf 963886874261880896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560226109437932765320) (lf 7305649324896429572116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443547861) (lf 1008905279020490804))) (node (node (node (lf 11074183301) (lf 7527091320773662916632) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 1062934734277804054) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 7674674288259443916838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3490077)) (node (node (lf 1712265) (lf 1008893184392413214) (lf 1712265) (lf 1712265)) (node (lf 516147) (lf 1099008059235991579) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 130850474541144) (lf 15101321375) (lf 15101321375)) (lf 3227993)) (node (node (lf 1253401) (lf 1144030862041055278) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 7231862344203410636812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 1008913529116033048)) (node (node (lf 303139) (lf 8265105227498765598796) (lf 303139) (lf 303139)) (node (lf 100344827939107644646129676) (lf 6789149499130388987926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140204310323383) (lf 123151745310784))) (node (node (node (lf 10134560903) (lf 9371864807339775852568) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 1071946881670430756) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 7305793459875714990136) (lf 53332287348761) (lf 53332287348761)) (lf 3408175)) (node (node (lf 86321931657363) (lf 8265096195010743402526) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150015983770) (lf 738665111585325064) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101296848) (lf 3228009)) (node (node (lf 48932092846089) (lf 139650057355316) (lf 48932092846089) (lf 48932092846089)) (node (lf 44535120453701) (lf 76974404599820) (lf 44535120453701) (lf 44535120453701)) (lf 7315742765) (lf 107212987432990)) (node (node (lf 1368103) (lf 738675560167014408) (lf 1368103) (lf 1368103)) (node (lf 1513262256791060552) (lf 747687704002871332) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 8658002029) (lf 1008918473160097859)))) (node (node (node (node (lf 1204357) (lf 5829873772398985314328) (lf 1204357) (lf 1204357)) (node (lf 1333096278577676296) (lf 1044920335097200652) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 48933972369477) (lf 7674737337554715590692) (lf 48933972369477) (lf 48933972369477)) (lf 3219847)) (node (node (lf 9597722763) (lf 1144000075715166236) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091735) (lf 936856485035114564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827027) (lf 8560181070686570725444) (lf 1827027) (lf 1827027)) (lf 3195205)) (node (node (lf 47832447000599) (lf 14362001452) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 7674728314962298044424) (lf 8523341879) (lf 8523341879)) (lf 7852630117) (lf 3441021)) (node (node (lf 1946329101) (lf 9371954895824997842998) (lf 1946329101) (lf 1946329101)) (node (lf 114912455614661) (lf 8560181040999756775438) (lf 114912455614661) (lf 114912455614661)) (lf 16577896691) (lf 123156241842220))) (node (node (node (lf 1409392645) (lf 1008889885857513496) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 747682760227078164) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 1062939679261392932) (lf 134704470204565) (lf 134704470204565)) (lf 3260685)) (node (node (lf 918820095354028164) (lf 116558702215196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362543159) (lf 1044949473161969744) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 9076861042636729712710) (lf 15101305037) (lf 15101305037)) (lf 3342673)) (node (node (lf 118209782161559) (lf 123151745286190) (lf 118209782161559) (lf 118209782161559)) (node (lf 1728707) (lf 8707908112678497615880) (lf 1728707) (lf 1728707)) (lf 7986864231) (lf 83567380365336)) (node (node (lf 2080612377) (lf 1144037459110920256) (lf 2080612377) (lf 2080612377)) (node (lf 15772262603) (lf 828743703887020052) (lf 15772262603) (lf 15772262603)) (lf 2023543) (lf 954863182198366262))) (node (node (node (lf 1105927) (lf 918817891968090136) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 747687708499165220) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 828753599491670054) (lf 122609976533143) (lf 122609976533143)) (lf 3326245)) (node (node (lf 10134659219) (lf 8264961087021922041886) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455200006170) (lf 134149009473563) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1144037465621446814) (lf 9076870070726705397868) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3391835)) (node (node (lf 48929945346069) (lf 7527091336166825705524) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736550504451858498) (lf 8560027917512914272268) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1621353597059760200) (lf 89620667170844)) (node (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (node (lf 130306155323589) (lf 7674737329858134196246) (lf 130306155323589) (lf 130306155323589)) (lf 16577896633) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 936839992360697894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 882806690624864312) (lf 53332287234073) (lf 53332287234073)) (lf 3424565)) (node (node (lf 117108525670547) (lf 123151745138732) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 738665114269679624) (lf 4362575901) (lf 4362575901)) (lf 106994141370981130044981282) (lf 3162479)) (node (node (lf 101715094446217) (lf 1008906378532094006) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933703852103) (lf 6051198666989325418510) (lf 48933703852103) (lf 48933703852103)) (lf 15906726093) (lf 13087522846)) (node (node (lf 88859811120685952352403462) (lf 891797947497889800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184724396580936) (lf 9076545771971115532324) (lf 184724396580936) (lf 184724396580936)) (lf 1711431637323710524) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 8264843990133075312664) (lf 1204359) (lf 1204359)) (node (lf 3020251147) (lf 698139315632504846) (lf 3020251147) (lf 3020251147)) (node (lf 64327135043605) (lf 8781541981979301953572) (lf 64327135043605) (lf 64327135043605)) (lf 3326211)) (node (node (lf 13624270987) (lf 7896026204447548293148) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 1062957274601717828) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 936856483223175236) (lf 1728667) (lf 1728667)) (lf 3342661)) (node (node (lf 84023517438318590189256710) (lf 1008923970718318636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325175) (lf 882780302345797640) (lf 17114325175) (lf 17114325175)) (lf 15638241445) (lf 3359103)) (node (node (lf 990878240020267148) (lf 954875276826345536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912455614601) (lf 1044913185855569934) (lf 114912455614601) (lf 114912455614601)) (lf 9224480056519836713138) (lf 1335342))) (node (node (node (lf 4630814725) (lf 10200924184) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 1062934734143586324) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 9003056033251550101540) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687)) (node (node (lf 1215997190170861574) (lf 8265096193911231774748) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3825639449) (lf 127553751547992) (lf 3825639449) (lf 3825639449)) (node (lf 14832738461) (lf 1044949471350030416) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 118208171532423) (lf 1008918473160097838) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926090784102505085681668) (lf 1062924287440945160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 6912794663) (lf 900803493190197272)) (node (node (lf 6509813785) (lf 123158724870216) (lf 6509813785) (lf 6509813785)) (node (lf 44535388921925) (lf 6789140491931134230550) (lf 44535388921925) (lf 44535388921925)) (lf 17114783987) (lf 1335360))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 891802890870751259) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 1062940778773020710) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3424553)) (node (node (lf 7748434236364146507923) (lf 1008893184392560670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 8559928836122088685576) (lf 1548443) (lf 1548443)) (lf 6510288977) (lf 3375457)) (node (node (lf 48929945346057) (lf 954862082686713908) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736550504384708614) (lf 6789149493632830849036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1908937) (lf 13087506460)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 8560226081394077073430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135256306679992) (lf 963880284506996808))) (node (node (node (lf 13356032135) (lf 711654505984540700) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796951) (lf 1062940781927301158) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691792317210304249880) (lf 891813889879621688) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3424567)) (node (node (lf 99516071190661) (lf 100059853537324) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094009373) (lf 8560036922513145774088) (lf 4094009373) (lf 4094009373)) (lf 1876163) (lf 3309941)) (node (node (lf 828746454143238280) (lf 8265042165009354391606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964745) (lf 7231862345302922264590) (lf 48933166964745) (lf 48933166964745)) (lf 1648386740300103782) (lf 963877533244899358)) (node (node (lf 1035927981061849222) (lf 85221278679048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101206733) (lf 7674674287159932289060) (lf 15101206733) (lf 15101206733)) (lf 140204310257855) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 711652308303462424) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 891797947900542990) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726246480931749908) (lf 936838888352776228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3547567)) (node (node (lf 9887797112474035109892) (lf 10469507100) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925142) (lf 107760730013723) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 1044942874280263748) (lf 6510321749) (lf 6510321749)) (lf 3260743)) (node (node (lf 87421443301523) (lf 1008905279020367918) (lf 87421443301523) (lf 87421443301523)) (node (lf 11806492703664705601592) (lf 8707754990291166740488) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16443547845) (lf 3473791)) (node (node (lf 2080563215) (lf 14227767360) (lf 2080563215) (lf 2080563215)) (node (lf 128106595131529) (lf 6051207677487115059220) (lf 128106595131529) (lf 128106595131529)) (lf 7852433461) (lf 98960543318068))) (node (node (node (lf 13221568645) (lf 1143997876691910680) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 828747553654112278) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 9076861023945032040484) (lf 65426915254343) (lf 65426915254343)) (lf 3162391)) (node (node (lf 1171597) (lf 10603560990) (lf 1171597) (lf 1171597)) (node (lf 12416639129) (lf 1071984265065775208) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 1062977062656868440) (lf 8523604055) (lf 8523604055)) (lf 3408215)) (node (node (lf 7896026205551489900690) (lf 15033172014) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 117111478853765) (lf 6051198665889813790732) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831) (lf 954846689523949592)) (node (node (lf 6510092317) (lf 123158993305676) (lf 6510092317) (lf 6510092317)) (node (lf 59928551661581) (lf 738672808166719510) (lf 59928551661581) (lf 59928551661581)) (lf 17114783927) (lf 116561319460928))) (node (node (node (lf 2617434119) (lf 112160387203096) (lf 2617434119) (lf 2617434119)) (node (lf 101716973740197) (lf 90170356072484) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1044926381605847078) (lf 53332287348821) (lf 53332287348821)) (lf 3440941)) (node (node (lf 46732801187861) (lf 116558836432926) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 6125057697579801018376) (lf 1564827) (lf 1564827)) (lf 123709958095056) (lf 3195235)) (node (node (lf 48929945329673) (lf 112162266251316) (lf 48929945329673) (lf 48929945329673)) (node (lf 1035937878814244998) (lf 891789697939456012) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040943819) (lf 86865915248670)) (node (node (lf 125356406513826) (lf 698134917183275016) (lf 125356406513826) (lf 125356406513826)) (node (lf 8707854107422429315212) (lf 6789149506826970382372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16376463544) (lf 954875276826345539))) (node (node (node (lf 10268778631) (lf 8264852999531353325596) (lf 10268778631) (lf 10268778631)) (node (lf 65424633159703) (lf 101160975794203) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 8707908139066776682552) (lf 778315) (lf 778315)) (lf 3473723)) (node (node (lf 117108525670533) (lf 112155286831148) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685050012) (lf 7231952413996934955016) (lf 12685050012) (lf 12685050012)) (lf 1892515) (lf 3309943)) (node (node (lf 237595) (lf 9371864823832450269238) (lf 237595) (lf 237595)) (node (lf 44535120437257) (lf 8560027918612425900046) (lf 44535120437257) (lf 44535120437257)) (lf 1958125) (lf 4496818220)) (node (node (lf 7046750245) (lf 1098963530357309448) (lf 7046750245) (lf 7046750245)) (node (lf 1843409) (lf 828752499980042276) (lf 1843409) (lf 1843409)) (lf 1148555359906676926) (lf 963886874261880867))))))
set_option maxRecDepth 524288 in
private def p19913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163412a8bbd02da361c5f280631b061a6c35086990e0e1b54382868f0dfe1b0c2d9834f01160e7c60184110c0211c21a7c025007e116c60142558a660c8c0308d6b0d421b5437f85b504ea09fc6c2414d981e2fdc0a682550aa60e7c60f834f17ca05946018c1f1b82307c2e68c2b184e104426c84770d8a1c1c061868f169600cc22d4437886e121c21c434f97ee05940e881f7053230a421f853306460d3a12acc0f029a09545fb8c1f10b62f94045803b175205846da85cd1b833704614485b983e303c0e8853f03ee022c14c803f007630a46018ba9087e104c0b0885910b6100c219848508a536de30a85a084ab051c0b48c1f1b6e2f946e08c29011209526e0c0631b7b10fc6de8d8284ab2ea460f8bf70b9a30ac2728c2704e2136412a895c9b6f307c0a3832303a214fc0fb8299185214cc21f834f9b7a0d3a0a6cbf7181e0c8c5de8061183e0564220814d17ca14dc13c8db6829b05342a98d249b7f0d546dec6990e0a1b0c23a84d9185536e634186ca829b2ef45fb8db9028e05345d48dbb8076022a6dccbbd181e1b245f28bf704f214dc0308323183e11046dbc3550d3e1bc43208d89823603046c44db597522fdc613827104aa210a6d9c15d175136c60a98c1e9aeb10ec21f8d750281038601980cd0826063c070434986520d226d7c165183d36b625a81969b5700d420980cd06760464346863f8e0a18fa6d3cc2b1b4e30a26d4c20117c9368619480451b4135263508d490b69369e6c1843f0d321c143618d9c9b4b1a3c20987070d8a11da6d1c4fd09fe008a32ac6550d4136861ea83469b2714c41a9448b9842122c6c985851845364e2878c270ba6364c5fb4d9f82c6367626c84749b37025410e4d99825e05e26cbc5b70a09365602b8d82891730842c2848a9b2708043648be49a931b5437f448b9846122c5f282011b29185630a86948917122c29e8d248a73352403e448b9846303c1918d930a4a14fc29c853b17ca309461481c9040215645fb85d3183e30ac613843f0be616342454d939b2636565fb85d31856179c6134d93840234945f24d9180fa000408c4d8f852607da68cc16b1a31363613a81f69a9335243474d8b805a116a6c4c19f16f5361e29f8d1e9b0b2f9429f81d103ed360e1918533087e0d526c0c3191aff13340d44d7d99ee1a6a083c267020d195636a86549af71a846bbcd770a9d35e624883d69aef1b543744d75852a30a222dc3210a22104419d445988b2123c22d4d738b1e147c2824d7188260cea6b7cd6b1ade046266dc32919b5045e1918355022e35be6b0869e9adb055c220885a9ad714cc22283549ad3019c04542a38a8e01ac1b042a185420b6c1514d6780b2067c08b4d658df618d26b1c00b02790d6e195835a9ac31bc4320427380e20d7a138c27305a609c26afc4ad0986137a67ac07719e9357609484cb08ad23c607a84b50869122e27785b30dbe1c1c37c414385e20be4478413f8916121418b85fc802f050c00b813e9ab716fc68e4d59839e010c0ee4103819e040a6abc4ad09bd029600e80a50509355638886618de619820f2c52303c9354e212849a83f30c540fc4d41819e04f2273c2cf1a821c2206ac18701aa126a272c4e7090a139233bc7030ced066e0c2819a9aa310142cb4d4f803214126a6c53706a70c8c1a94d4b8646018c1aa46f58de21bd26a4c7070c45351e69c86aa93e30e2c1b889f09a8b10646a1c70f0d6b1c0c35a4d418e3219e269fc305063d34f617885e886730c8419c4d3b86460d3a69cc7050d3116462f185909a6f0c84286837d067116462c8849a9a6b033c0824d33899a0c642ff4cdd862a33722e4c4b3067a0f6223dc5e1099217242fe43c985f215ac2f641a9830e06a21e2c3c508f60f22698c49f08d21372697c00300020eec04f4d2d839e00f4290826503c5183e02483448c1b0024307860c9a57157c1d9436380ea0d8a694c5e10b6e17f4247859686c70cac228854706c5349e68486249a4b07440fa4d1f83a2347a691c1d11a43152c0fa4d1f852207da68ec3170bf5108e21184290935346e29f81f68d93074429f81f48c27184c36484729a33033c0a04d1783a207c268ac329039e012c0114d13881a11ca688c3910c9d1bde28d83d306951bbe38286ee8c2b185437b4d0f8a46012c1a34d0d887611ca685c3950c9f14f468346198c32193a04cc18b0131342637886c886bb0cac1ae4d0786560d7a682c1d11a09340e1958d029a0b07dc29f854b0751340e2a5835e9a0315240fb4cff81fe03bc01140f981d603e40114199896a066267ec32b06c533ee195854b06c533e6348862d8df618b2339c6930c7b1bc431e461f8c3e19ca67bc7070d1d33d62a581f68daf1b5c35ec7190d791976386865c8d831af438c87088c37186c3604cf388e633c634787070d8917ee2f085fa99df19bc381870e99db191c3844ceb83a607541734ce999c20c7a06ac0d5035119b6386866c99cf0cb4197849a889710042254ce58656150c671c07506bd3386385868699bf0bf40798cd6850b066c0cb82fd020d08d611a82cd050933760c381270351336e28f83488dbb1c8c18f868b8c3e1a2a305c60b0dba13ba334c6f30cd1199638c866499b3033c01141ab830e06aa38bc40308691c2e386870a8c8f1c6438b461d8c3a191a0ccc18501ea066266bc1850331) (ReplayFast.packedGroup 6 0xcac35081168dab141c61246a18876110c1518c288c6b00d467a45078a86341a0a7c14f183e36cc08b86a1177a00140a7814714ba00ec06786350a0e142c284850d184e308c601842f065204141a586f707aa0a1231ac6a1177a033c08b8067000a303c60f83750c6a053c0a3852b0646080c5fb8d751af60d52350cc1f02a6053a34cc51b1b411a0636d86808c6b2f940a78635022e01a46d881f1177918d60a785b39b5e2fda0fac069000d053e0a78005022e16cc0b78bf715ca045c03481d10c6a15240fa4635822e307c0028c0f06ea053c2d98169177a1104295832306aa1a7c378864102de2fdc614827b1b1116ce0028c0f183e0dd429583230b662ef42208dbe8b6716cc0028c0f183e0dd408b814f0a560c8c03380cf1aea36fa2d9cd01022e2f940348005181e307c1ba85b3000e30a46c1869d0df618d40f88bbd0182030c5bd8b4b0bb7067c04680b283e3074414881f08b67045c03481d1000a303c60f8375029e14ac19185b3177a11041aa869f0de219040608b7b033e046c13a81f08b67045c034803b000a153452e80cf01160a641d185db01860ca428f842f1a6a0d2c25b828489171a7437d8635016507de0c7809e829f307c0fb8be509162ea46078117029e2ef40b685b2829f00141ba852b064611041aa86990d3e1c1437886c30c8211cc0a7841504fe338a2d9cc0f183e122c5d4811714ba16cc61485cf1856309c20a80c309ca2d2c26c818f10e236b440b45b3800a0dd46de44ed81822dea0fbc48b17520014607852b022e01a40038c29183e0dd421f8d830d421a7c36a86f10dd21bfc32081f704ea0a440a78bbc83ef045c03480071852074400281f70a8a309461585f30a9e13b42d9448b8916354e5f28d01800a216e1018bf68917303c0028bf7183e0dd45d4852b0646045c0e880691a022ef4066844109160d54614869f0a92216a680c11700d2303c0028c1f06ea0a646d34ae584062f9242dc6f10c8236340a7460d80d2022a14cc1d105323402245c323091507e60e881f9034914be306869a822f0014572820d17ee045c02b852f181d045e0028ae5040a2f940e8811700ee348208bcae5183e058c42d8ba9000a2b9408b820517ca08345fb8d5300e635b422c4d53800a15341d58ae5181e0de41028be5041a2fdc003845902d6215a42dcae50052056c60780050a560c8c5728379022e10ec68d8354822f0014572820517ca07441068bf7022e0a4403981f0822f00145728c0f06f214ac191820517ca2ef46a9806f16f6307c0ab844106aa1a64382819f0c42216c08b4d6d83a20a4c2a481f29aa72ef40028ae5181e0de41028be503a208345fb854d183e0eac6b682bf03e1029625b80a49a371a64382862100f9001e0e880068d671c343594cf5864214346b84ce39852173c6134535864614d2610c07719f510ae2158d52901311044da470186420cea36fc55d1b35190e2958352829b07440a6453588820d52297c0550a5e07445f2452f80aa014c5f28bbd029b0a4467a40658126126a027c07119f9001e2a48d8e800b013c0a68365184214f419586df0a5e30842e98c270ba230a42c680650a6a307c027814d06ca017c221827f0b6a1c043418643029e2ea40028ae500d61be2002c52f18421744614806504fe14d402f85d3184e163460f84430b6a1c04341864302ae046400385810b0a3094611850f0009053e066814f02311be60b78dba8dbf338c5de4075865601d4228836080cb3084027853d065605341b2806517c91a3e25984348cab14f41afc32b06bd14be0278c210a7a05341b2832b0a5e0d7e035835e8a5f14bc3478be48a5f3084027853d065605341b2806580ee0d7a002c52f0ab216d437c87010e0e1a0c36f864309de001408c404f9842303c1918809009e346c572806700d22ef45f2853700ca2fdc2e885d3183e30a4613844104fe35ba032c8091a362b940348be500ce2ef413c8c0f0a6e07240328b7b009e0c8c6108c1f08821604612822f0ca935be2c685b50dfa1bc434f83569a37303c0a68377183d2026607814d06ca30846b785d1183e30ac614837706d210fc5728c03007e022c0b682bf177a116427284d91316202413f8d1b17c935be6b78bf68cab07bc32a83569adf307c61584e509b20c744d145a18a22105c2d04d49833a04f2365c09f045e18a405a86338e0a18ca33cc01d0179059e38c8679059d0536610814d009e059c03b807500d62f945de8ae50d9617442e98c1f1852309c0ab827f0a6a110c2c685b50dfa1c0437886830c4a190c6c8485b800201f2365c07717ca01ac347cae504022fda0b3c14d009e308460781670d1e019c0348bbd17ca14dc2e885d3183e30a461384411b06163413f8d4881c703340a78413006a038a347cc21029a059c6078ae50ba2307c6158c291b2a10fc34c87050d86367a2a9c15f082a11ca0b3cc0f0646013c5fb816700ce01a40328bbd17ca2dec13c8537183e056422083550d3e1bc4320819f0235059e5fb8ae51b522fdc027807300de2ef45bd8c0f183e110457281671856154c0008d6709b2190c6dc84748aa711040b3807d0c4e1a0c3658d9c86a30c8c1a8448b888a09ec6b7414d89162b94610814d08730cac29e839906bd0d3e0e88cf484ab170c150414d89162b946108c0f029a17442e98c1f185630a46138533087e)) (q (ReplayFast.packedGroup 6 0x1ab43484641980a30b45a685db0066190442c46cb8de601ac29e8b4b180a0df461642a38e0e1c34365800516fa0a8c5bf897596fa1c1c5b88c2710122de2151cb71028e09fc5bc8061088214ac1aa869f1a12135c23a427f96e201ac15186d9170a2dcc13f844312ea0afc150470d8e1a1b2c5728515000a00fc1a3834906521c1c0ba80eb0fa201fc01184e5076226dc04c8ce305ba069446c4b9f973e2d0267acb4108822d32572cae50e1b05bc272870c9857131c0d34c0f9692063c5d3470d800a1b2c3864b9f831e2e7a2edcb4d0bb62efa572c0050d961c1c6158069181e23645728ce3833e135c5df4c2b8e0e0d743658c2b136a1bc42208bc1176e080c5da4c2b98262fd41018be2983f135c60846f18de22fe21aec06b06b91b2e0028c1f0d96309c614cb7906de2df2613c06b0a791b2e03f86ca984b2d241b78b4c835b13340d646cb807e307c29e851506920d1c25983b506521c1c00286cb01d6308c0cf8c25034e12442c283dc984b16141ee83b10ed6008a611cbbf06de2eea60fc005183e01ac36d4c1f800a0d7436d4c0f834a0c5468b4c038762026252dca5914b6126a5f2c19f178122960cf8bb489d3067c5db4339867213a41a9470797ca019c383800f028204f418a88a5007600e400281ab098e1c32452c067114a14f4383803f16f71bcc00248a597ca019c383800f028204f418a8005007e00e45bd803b114a215a5fbc6090d1922960d58485098e065c4db81bd11492f96042870696f7019c5bd4bbd96860eec5f04ba997e60eec5a24b7b86ba209e4138c1306fa30025a5c38706f6301a572c4e5136d150e52e806286c3150c1b04a5d9a8e0fba42dcb7d070e2dfa42cc3bb1a6d163e2ef858f0bb9209e1b88367180d205e1da83bb077a300460a87198a360d1a383c06706ba022c0b4870701860014272870d936e135c5d58b4d031e22940cb8195090a0b440d589b7132206e446c4707800a1b6c3798515068e0ed4365c6db01861604364870717c62de45d38b49182e016c3654707822e0dbc5be8be717562d3461886cb811a063c01786ca8e0b0284011470390ae26440e089b68dff033c6a08141062a131c0d544b18962065a37ec4c50df712bc27146db8db630441b88c2c8def151469246f38de630441b38c048de70dec1b78c008de32f9c1018c2c8dc72e8c0c78b42801318f400446e190aa209c0d888168db70e1c1b78c128db3152c1b0453d8a7a0d82142c185050907e60c381f881c3057407041078652041a368c3291ae5076e1918d6a838f071c0ed419182fe064219ac32106690cde1908336834706040d141ef839207ba1aac32306a90d5e19183568c6b0e0431a46b98db61b62354c6db0d711a0e36d86a88c2f1a0c30b46398d0618e2318c6830c61189e34186268d4f1bcc35346598de61962337c7030cdd195e38186568cfb1c3433e46118e1a184233fc7190cfd19d638c86748d9f1bc437e464d8de21932356c6fb0d5918ae383862a8c131c1430444ef8dc613ba366c6e109dd120e36884828cff1b34241467d8d9e120a167c67d059d19ee33f82ce8c2319ec16740098c220022304c6090011185e30b80088dd306146d646df8a860d6a36ac05d1b250a8e19582a28da70ddc6ca4273865609ca0f2c1cf03c9178e2f18d5080c7018c6a646a1865a34aa307c3290c1d165e0398d1e81af062406b421d8bc6165a0e9c1d3043917e62f085f88bfb17842fe45ff8bc217fa0f9c1d103e50ece19683b2832b06140ca4197830a065a0f1c1cf03c5077e0e781de83c3073c0f0434586520d121a5c3290695158e2f2856286c30cac1b0424783aa091a0eec1cf03b9069e0c381a6835b061c0d641a5830e06921a3c329068d0d0e1948342853301cc14c40758a8e01d234ac0731b0d18de0e986de8b6701bc364447b862e11ea1e8c5e11a65053e1948d0e822f01740318b72820f0f441a34005800a303c0a7805d0d422dea02fc11f00450016002805f020e05342d9410797ca045c08386368c8318cc3464637800a045c02f8067183e05945fb86f91b65001631b811700be019c6818637183e00143208bf6800b2b940024641822e017c0b6806714ba001404586f9007e00e45d48c031696104c1c0818f10b236b44094637822e18dc5f2854b00be019c6924637822e041e1c98c03183e0d940838636867702e40114107822e0cec002852d0a1a080c5fb80c3169600cc276805f019e045c01d80050a1a0c840834637800a14b408b83931806143460f8365175218d4276cd770d290cee002805f022e05b442d405f977a0cec02f811703a201a40308d21181d0cee08b805f03a2053c0348d2082370e4c683405f977a307c0a984ed177a2f943508b7b022e307c02f833b1852030c2218b4b033e023408d86410de218dc05944ed977a2f9413f8c290677045c5de8be51aa6017c0a784ed0726300c1b28c1f0186173c5a58c27185600cc20884d908b633c423b41078676116c2068107184d1a8606081168d0301ac67e465389060b3c34086d289db307c08b86e902de2ea427680cd00be053c350811700d6359c32086f10ca61bdc02f814f022e01ac002852d039207bc11786d48dd3045c02f814f00d61ba437bc27f1852151c68346e980be307c0a786a1022e01ac00286f901162ea401f8c03064214341c08daa8d43) (q (ReplayFast.packedGroup 6 0x2d0426b83bb07d1045626b83e908ee0eec2098b3e81970c8c1cf8365180a135c08a808101862d1c04680b3033a067c5dc8d41027a2e94065827e822b051c23b8475088210fc5dc8c0d02d22e9420a85cd1815040e02d81c90072000c1cf839906ca00146088c01010e022404080c3183e2d2404680330776040c19c8bbb02a6063408a845b023a174c60c418d80660c8434686910d2618243168d0908ee032c697840d031a041208ecbf51776306c150811c8673350437f80cf02820c540d5848509220f644df411588b6173460c4103969200cc5d38c0f0826027c67c83368007040c5be8103000600e41b28be71822072402d832300c61a743518d650de2045406185da822b019c0b680c3169a0234059819d027a3504065827f1755040e00180390746040c5b98b7f16f20ce408b803906ca001426b811516e2054c2208974876f342434f411580ce001401f803906ca04521abcd8302b310fc42d411589ae0d4c34e869f1a721ab468486e507d205641da8b810a360d2c206847708e205940ae843f16ea2dbc08a8b84820700e400183a306ca00140818be917c6017429583530d3a1a7c69c86ad1a121b940ac8beb0a3600fc26b83e9076a0d2c206847708e205940a9815d087e2f7c5da8ba317de019c08ac2951a31040e01c80030746040c08a427f805e185a081c00500720d9440b810304fe150c177c0051776067c5a5427f89ae0012081c03f00ce030c081806304f71a7435681ef89ae0fba081c329183e07bc37f80cf1a82346418a87f50356008c15e848509220264081826785aa066a0f7cb49011a307c02d81c9181e2e9c0ae802f09d209e40f783b5077a1b0c60a84770a360716206834a822b000c01c83a306ca001408a8bfb1826018c34e869f0d5a342401f84d702ca0fa423b83b5081a0d2c28d80c3186a0ef45a741598a12153a08ac00300720d9400284d7000a080c2a18bf4800700e41b280050726000c5f48be70186135c5f08b43177a1bca001c03907260d94002800316fe2ddc296850d01862cec05bc4ed0d95000e0e48039072601ac002805b02b2000c6168c050112030c5a686cb0c521a3431985da8007016c01c839306ca001430688170186099c13d80d900062d3c5f2808d0776135c059835707d1000e02d8ae5168228140a9819f038a18cc31f80b3016e000c0f48114838b135c0a9864b0d561b0c0e281c307d211dc23a82ef095206441db840f087a191213dc0c300b6072413d8bc1175a09fc5a7427b8c6a2b9459f426780d6030c195827b007634640678d41051e06ac67e848f090a124427f802301320b540cd81031a6a099c218427b80d6030c02d81c904f6030c328427b84f62d3a328c629167e18d626b815d0c6918a6190808d0d9600cc0f7868c8c1b016c01c839306ca001440b80c3168e02343148bb9033e1832314c06b01862d1c046805b0c5235040ce860d89ae02cc319860c8c5301ac0618b47174a00bc046805b0392135c0ae818f09d207bc306c6ab07dd13a639384b10e8909e61f4809f0c621aba0acc05b039200e41c9806b06ca00143788651102e1c1c5fd80c3169e09ec5e0815904f213a4306427b877600cc046832104f607bc20684130c522eb404f803b031a34d213dc321011a0eec0f7827a8e0f080c06184d70e0d205e044803884ff00d404683bb04fd1c1e5a28ba90de5191633f86448c6b369431a4651980e080c5f9427f86420334209860904f71a3419b41ef8c66182405980cb1a9104760ac827b0886212a070cd3900c502d618c84cd035500e601c80e103de1c1c3284039816a01a40f780e10e0e022c01f803900761b64002811d04fd1b2e0198858816b1c1c05a81ef01c2194608e8b7086bb144438040b583de038438380b5176a047642b89b5021e04344b9881711b102d638380e103de0d7405a80c30ca2215c02c80630d3a1a7c6b28d610d9602cc05b8003011a07a467a811c8d9707bc08689b48ca3215c0a98c10816b030c1ae81ef0e0e00145dd8bb516820174031808d0d3a359435680b5045e2f141f583bd0afe2f0a274cbe509d2080c4524639807e14541a3460d9046205c42443398a5a14dc60941ef81c2001430681ef06711836365803f0c1907be070870706ba07ba1abc6390d5d07be0028c23033e016436d85810186309404680b31aca1a743288b4b06de2f9c6188537045e0d5c0f7810f106d2d2e6088c1f02a621b4615882292eb0d5442dc69f1a1211d240bc3150349202611f80d6867330a4035853d10b5038606180e08547122c1a9427f96822eec5dc8b9f011a00cc1dd805d013e18a43168d390d220ce2070c2a30e0e001436580e116762ddc5b88b7d04fe2de4030844110122dfc00286cb12e92026019852b10b235f41aa47cf886612541ec40e1800a0a8c365870701c22efc0cf87cf095f136c61940e1800a038461382a30d961c1c2578809183e067c3e7c9b718562362257c00516822ee426b83bb136e26c425783d90922137a320c0690ded03861ae800505461b2c3838b4b00b2038401d87cf101219023e7cc0118262d2460f88170de50386002870705461b2c1ae8b4b00b203846088c05185a2d345d583230066216404680cd0f9e2fda070c8091802304c5a48ba70066216433980e096972d045df8bc117722b9626b870d87761bce019885907d2) (ReplayFast.packedGroup 6 0x8f414f4155999e05540f88ccb067207c466580250016045c59a86c918c207f41008c3f1906012c0238ca117661b246308117166a0154661815f00fa188c67b845b0ba6334a0f8c00b022e2cd4102820d041631846418c3f0096011c0218ca117662dac1c281f5195e097c0f88bdc84bf045c59a814b066d05566678117166a097c5b581550672332c102837918c20d5c65743399986045c59a8389031b162465c4155822e2cd419c818d1996055461f81fd040e3184641869502a22f720aac117166a145c0f1815517ba0e4c630820106aa320a1c9c0730d910d5608b8b3504c62ecc0af8cc282ab045c59a81550296320c1318bb2831b045c59a8339040a08341058c61190630fc1aa807317ba052c0c643559a4a13c40f04339822e2cd419c8caf06aa332c1028c6106af01dc6914355822e2cd40e28c3f03fa318403b86c886770e441a341f5822e2cd410281f48673045c59a83378a62015c0138d1b06a50bbe02882ee84bf045c59a825f187e07f4630820b1996081c641802b199e1a545ee8117166a05442d986c900ee32bc5cd8117166a01440628cb906e60bba12fc117166a0ce4641825f18c2081419b4339822e2cd41068337838a332a12fcacd159609840f08d5909e213cc12f8d25002a07cc0e9828d05cd0bbe68d86d484c309840ee42798d6a120a0fcc48508ad07de09180d683df019c0b6808a838b145c0f0413d88261c0208bc0c71972330c08b83650389045e09e8c610c82333c0608b9b022e32bc36a869d0d5a031c65c81ef1985070e29181e0822f045c0618b6a822f031c65c811709ae330a08bc1171766063c0608b9b197204f4630802f011a026c0348279076a0eec650803f07260d1436c86e91abe229a09ec117176603045cd81f71986031c0618cb916d605740c784d70a8632bc17781f917ba04f40cf862f0c9a070a177c1f7018e32e40618b6b1986045c5d9815d031e135c2a18caf00ce07e409e862f1a120bbc0b68c83040611d4665843b0a790bbe40984b110b904f608b8bb301862dac01780c1173602340c780c7197204f404f8ca1076a053c31c8c3f03fe332a151c03308820a3e309869e84ff0334046802f064614bc019427b807a07720fbc27b03ed002601a8321019a0024071427b86ca330c0e2c38706de332c32a8cae822f330c0608b9b007607145ee816904f632bc06380c319722dac26b836f1ad2045c6308641199e297436a4117811a0dbc02e816900ce00ec03181150d3a1a7c1dd8d651a123284059839f033a332c6a0843b03fe30fc291811684f7019c06380c319722dac26b808b03f332e41b28393073232843868cca838b07140fbc0c7197107160e28ccb01822e6c0cf80c316d602340fb8caf00d610e20fbc05906de11042458350838b03045cd819f00b20e1c0618b6b011a0714657852b054507161f1806b038a07d66918c60838b01ac0fa8393038907d637c820319050396349863d031e03920e4c0f305fa12dc66b41c59972330c65081ff040630fc641803d0c6a06365d9826303b9032e1ed848907c10186067833b1a8100ce03085348007032c0c68b79102e000c5b8803316f900e62c6845b0b6a1b3c3494003819606345bc8003007200145be836505322e1421f84d70a66297469d4165847a09aa0acc5491a49040e0cf844511c1032e01c8557020630b408180cb0072001402e83650a560d4c34e86ad07de12bc002411d885e0d2a081c0050072040c26b8003019601740348365023a07d43648c3906ae054c0ae8bc1175a0a4468c411d8072000c065810300d20d94364800509ae01745fd8165023a0d5c61c829917822f940fc844111c10476292854906a6056461c41038196001401c83650a56017413d83528123158404881d2819700e408180cb18220e6461640cb8a9a00e408180cb066206341d141038072000c0348817038a0474609839f05de1a54081816517e9071600180690dee00e41b2800509ae063460b82ef0a4e0a641f78c1b0d561ab437786e70a9e13ac2bb85f318390636001811d80d233ea08bc11508e20ed40e24103800a307c0c68c011822001460f8ba7082621b443484ad1aae123c21940cb98220e4c60240338882054c43540038072000c1cc80cb16e62de408b853700720e645bc8b7d06ca00140198b71088207dc1db83548067001401c8b7d09ae0e7c5bb839916f20d94033810301862cec01983bb023a05940ae8b7516de34641478d410dfe0a540d58b85090a124421f83d9138d04760338a19023a10342098b6f00761bfc06781050e861d1c43280a50045047623b8cf1066d04560318d4707d1040e0a3816916de00d420984770d8a1b0c67b8d3908b6360c5c185cd1709032e01c80030732032c5f1805d000a2f9c1b28103176a11041a883b703ed040e01c80cb00062f9c1cf8be1000a135c044836500ce030c5a18bbd011a00cc19c86e304f1032e001810300720d9400280630d3e342434e86ad1aca1a6c31586a300b60724065811501862d3404680330776027c05981b307d1045600280390392016c1b280630d461a746b286ad0d3e34240658089073e02040618115023a11040fbc4d702a611d208ac0630d3e342434e86ad09ae0fa41dd811502ca05745d48b3f1a321bfc14a8b53087e274a08ac115031b1bfc436413d806a02341dd81f6823b)))) (q (q (ReplayFast.packedGroup 6 0x27f23ecc1890316074403b80228ec702044f945b393fa02041ebca6503fa082c1038a77157a204c54241db80aa02fc508408180aa28441f1804309320614246818b015e070c1eb40558102289c3ec805509c629da02ac76313fa01540f385b3004e020451382010e8e2a141f08a37115201c40368aab148e052c03e86211a72076c2e88aca915316cc1f08a370a2e1d8c4fe80270312062c68a8a9702b601f43118cf7031a099456445b38ec627f453285b3114f082c55e45b38102289c45385b314ed229e532876303fa27f23ecc763114e27f23b1c0810182289a040c76313fa0f8c24c848d01360f743ec806b155622a454b806b1556061c04086e70c720dc455e48a987760d9c04089b08fb31d8c4fe83e30932123404d83dd031206140c58a05152e0eec3ec88a8940b061445287530fb202743c148a98fba22a4011803b031e28da4f9c20714c9204e34a853f0926125c03b8812914f0e2455c476380f202c404d83e301911d1e53b820515791bf600580bc8a1706cc46844e38316061c27140b78316061c37e80b709c701bc05e40b7891a124c2c386fd09c616142bf80c10ec61d1c24c8185091a02dc5078ac514e6136c0fe8a610a3a0784025804707b22a5451a83bb031e22aa05bc38b040a082c53c8a09149e149c28e826503c229ec025850b016e29aa3b1c9f913e6062c0c389f7070e1b9c1d5807101791d1e557820514dd0bee25582fb0bd91bf62c3857f092612342c280c90dfa2abc2718a21156a1d1c53781d100d20d5c4528d2515422a3c27e836b0df51d1e0c38a548dfb03242bf84930b0a12340c384e30e8e1bf44538a0500d6287c3b18a6706e22ab41178a6c94cf29cc1178abe943f28941b88a1e940b061c45289758ed61edc0dc87f4914f061c4538975140a29561178762940b28941be8a1c92eb2afc1be8a98914f29cc1be8a6a8ec7231449581b9127d1bee0c4818b030e1b9c0438089004606140c386fa8dfb06240c2818b030e1b9c040808701121bf401186fb8ea61bec39881af0ec51bee0dd86fa8dfb061c45387bb03761bf23a3c18703a201a41ab8d25114a1d1c043897493db124c24b814d80ee152c0a649b594ce082c55f49ad8b7a114a4bac6e711b325d446c836b07022a924baca8d152a0dd454948d991b22a9a4b9c441100123661b48ab6829b053440948a7830a1d5a377c0dd0ddd22960c4818b065200fc0114865920a220c0d988bc90bb06346c58a3290b70af4137485987521b9a42bc9ef06d627b240bc38d070a2a4a280c5010ae504160c48185008e0412148c291028a05342294813800e115c67e47478312062c6d144fb89f615ca3a2c1870dcd1cb6396804b007e279a396c9ed007a2952147c43f051e360a132c26503bd1ca62b785710a091c9e197832b08a91c3625a8097011e126c16c819a826f04cc09b802282730c54265813903511c1e25c84bb13591c0618a812703491bfe2658129034d0b162658129035108b618a81350349089e11682c5044d1bf63a381b90e591bee39481b90e851bce1bf837d16651bc664b8b170716327a377c4a50b3e17bc6a1841d8802118c20e46e791b20ffc4c881b9136d1b9617686408dc72bac61a820517d51b5628085ac8d9f16f426485fc8d9703d4374467985fa19e21e4c4a10a4a0f22357c0f5086517d638e85f48d5302ac0cb46a18c0616d2348c54903e518ae315870e8cf719bc12d467981e60652338c51d03c119ae2ca80d08ca3059c32d82248c9b01cc68b464b8a3a077a324c5bf0bf914f61868181059e19ec33b86690a7919160f48230849b09340c843f587ea1bf2240c25d0cd619c40b386a909021072320c215045118fe2b584a70bdd18d625383c88c5f0c7c163825c8c5b036420d462b8d6a1072314c3090be9189617a859f0bd50fde1fb86fa8c2712441ee460d8a360d222edc2f119d217aa2dac31f19c217b22bbc4af078113ae17a84eb0bd5158633b86488a9f147c1a345458a8a07ca2a1c40701ad0ffe1ff84e48a7b0a040cf82308a6b173c2fe453188061152297c1e9050514b606c82708a4b1c4c35c84dc8a2b35541124509847207a433d8669046513b62a3835a89d733bc12e44e98202335a270c6b5083113562d885f48963130c27044af8d061c4a256cb97033e2f6a245c3b3093511d60248718888b011c0ee443d8a2e077a21cc1df03ba13c40058d2482c30584209803519e61c02217c517007a07821ccc399184d105e0368cd881a30344123435d880210621aac06d0cf205120c6c41706b905560708620822f06340aa8261022e3182130c06f0ded045e0aa8117166a08142c08cca831b045c59a826118c206340fe8355008e30fa207c1670cb608a21aac18d04c2318408b8b3503fa08041028c3f19060d54665418d84c2318408b8b35031a080464143ef80520e0c09e43e98086078219cc52103bd063608b8b3517660984630818d040a332a0c6c117166a00a45cd80510672174c66a8cc319a6057c20a807d0c4a342423b84d503190f86023835484d3011c290826903c50a3635f84468517024c350426182aa151408b8b35159a2b2c69281f3002a002c2c08ccb041a082c6418c3f051a0a2c13082e707b715840e943b784ca078a083c51507360114083433b8a2a0cea1aac51704c6078a12fc0771a2107d61d7856283e3) (ReplayFast.packedGroup 6 0x28245178a7b14d6362c0af81da80132adc1028a70800f00d4014851d03be092404182650ce2012c0238437004a002c02181d70102124c24b803309c6001c22b802b00b200245128a23142e28a450e88170072362a02cca45148228ac5218a4b149214341f784130b1a36da004c05100122adc5498a331576205c0a5853910b90026004844315862a7451d850d07de00e633980e2801305f40c281870012072c0e6878b0eb21dcc17b81a10ca1002601c8a3b0012285201cc051086e061c02c8a35147228c450188170a52362c20880390642023434b88e50222185a02cc009141e284c50688171b16163413f400982ae01440468009152a2a6c40b85531a4e01f2015c493092e115c012872d13ee278c4ef89e513c2280419080e3082603340468059088618ec3ff86088053020c0408105005227e427189e1005627dc01989e5000e28042218493092e115c0e881890316061c0cf8153104a1ddc0b98023057e0124682834f10ae1b9a015c0830102041401484e313c200cc03b81028053020c0408105006606340148ab7010e01dc553837700de09a4530802b02ae0bbc2bf89b4810f020c0408105006606340148a6100562adc0ab80530926125c0038ac308ae021c310807d06ca0ddc36c8aa6810f34e43698cfb154d00ce0c48493092e061c0398299052100a61058a5f010204140418087016e28b40af838d0052002c02286f7140e26d419b89ed14b100a6029820b14be02040828083010e02dc516815f00520ca41c684990926123424b87d914b614ac68d8032816f146c1948a5f071a074424c81890926123424b818b00921f640118a5b00e614ac51e8157088200cc34f8d091a2618341a583cf0755021e1058a5f071a04142498497029a061c42c4083810202dc043808304c5021e4f5808713f102de04086710086161c05b41db8826039205bc0b709c6032205bc0b713f227a410189ea817b02f4064410583b604144fc427f8c2a1682134ca25041628620c6ca45041628f2081c08113ca27bc2498497030e35b4500845d020502de05b818c84c72a0c1058a528107083404141db83b629cc0fe8a6083b708141058a4e831b2a0c1028a68820b27a40ff89e6816f08341008a72810f082410689e6810727e41038a608103061c05b86e7010216140e88069114a340c46c408180aa021c0408082816f021c02a8081020a020e0418585016d04160348365092612340638104810f02040c3818d03a201a4452858503b61b9c04380c70745021e19580870fb1076e541806903a2229453e838115010636040818d0182286a0c6c08100aa020c541818d00ce29a424c8185091a031c0618a0b0b022a1c117879711da222c452809d07b224d20c6c08100aa020c5418a3f033e16045348187150e08bc462410589be061437d810502c305840d881b90eb905863a881b30f9104160c281870ece1d2c0df877a816f29840fd8a728107020c1048203149d020e52981ff14d1020606180b680ab00f4338403580aa2acc1a98ab901062aac02b8263152e00d4532803701020d940828a4702ae01f404080790106098c1d48aab152e0d94311862119ee34e46c586d303b5041604080790106098c1d4803514ca07f41038a770d2a2a12041c3d7006b020402a8ab3006a002c01e89fd01062aac1ca8abd040a348c53b4083957200d401e89fd00ae011c51b802501020d940af807d006a020401e834d04c60ea454b8047146e104c4fe815f00ae00941b2862319ee06340828ac8806b020c134808106ca00d455e805515662ae41ca8aab074227f402b8083146e057c1318a97082604162e6828f022d020e02a8ab3010200d455e83a113fa0e545558263152e2ae428b836505ae0b945648d8b0d1a34e43698acb0106078c2e8826e8107020402a8ab315720e5455583a113fa0d941318a971592362c3468d390da62b2c3498d090822125c246843107c204145428147040211cc53b8441071d00d60e78263152e020402a8ab30312124c2468497031609fc4fe839715722aac0b08ac90862104401a8105010605a40118a470e4e25ca01ac0551566020413f89fd157205841318a97072e2aac295850d039e0d940c482d705ca062c0c38a37006a04f43468d390066291c033802309ee078c137816d057a04ea0b0c08100aa2acc13f89fd072e2aac55c8263152e14341b28d2d150a09a451b8161040610fc2208a7715960e3e14c8a4684ff153413f8aab06561f643a3427f84c601e42a68081069a0ea2131c0551566098c0628a1084c701545598081071e2aac1ce89fd00ae0e6c55e852b15720d940c48493091a125c0c5853314ca3454025852304c628dc3a3820d00de01cc5428a27148e11541db844104fe2b2421a84150ffd098e2998a650a46012c02a8ab301020e744fe839b157a08340f18263150914ce02a8ab301020e744fe839b114d020602a8ab301020d4e06389fc8103020402a8ab30b121d1a040c74506a601dc0348aab010227f21a9c353157a01545598187018e27f4373838d15710d4e02a8ab3018e27f46858aab030e1b9c040c3771571015602a8a11018602020edcac90b9a2b2a040c5b303b6289c4fe8051010229940158aab06e61d8c542853306a607f410586a314ee2af4313853f0b2e01f45238157157114ce29b853314ee35b456547638ec6)) (q (ReplayFast.packedGroup 6 0x1d763ae820704022faa3aecbfd03fa31323acc005197a094c63d469383b20012315c18d0b3e18aa274c4e90d25135615e84d4814b061405241a3861a068a1e7c0eb079d0bbe25182ee82030bf4080450986161422030c06d00c116ae18789208743144c28580fb96220df459440af81f616ac1d080ae82c313440b047518c6a220a218c74b0fae117c3ea40af858210c200ac015001602ba3a5c46508d220020fbc0e903ed05860b08767037e1d2a3a3c51f06950f560228346858f0f54163474595fe0dac580472d98d60db463947278d0e0c7a28bcb110a2e2ca221ac495091210d2059c0f302f5014602880b28e1b0e1464945138a2632641b68ca88a2f0dac58d451386f20e1464641f7881607da0a7c14f0686183c28f827089f7144c28b826c868b13ec1a245018942127c3f044fb85fa03f4022819489eb13d4280423f858205ea054c0a9004507de11f81f6871f13c427d404180820e3a285cca319620de459140298052142c44e4029837206fc43d402580520094014881f037a21e2014c1c1005100960db8024858f146c16345298e1a1cb439381ff041614a2396c70d041a080c294472795c208145ef470d8e1a1c9c0fd82070a511c9e62581fd160d1c365fd8be904022ba237dc6fb0e1a07fc1058af48e1b2b9c1028be68df730b459481fd18a91bd609484548c130bf40c282e599d60b9417340cd81560332297c30b0a5d111e25c84468537005414d41a38982044c0d145a38b461822377c309060e23aa36ec2d10bf91b666ac80ca8da708e431246af83b2256a086cd59088a0652085c10b0219068625a81a08d2b0a5c1734621896a10ca2cac319092e1b3c0a04297852e1652148cce70522126a274c4e9041a1882349cb751712082c27446838d0224422cac0d30b291a060ec89648b2b165412340739a2e0a2403981708cf705fc0c0887e8ce7076457740ad896e03c405646718dba047232ac2b512c9192617882a9031a18fe6708d3e8c7b0ad44d1463b83b2244212ec2eb04b902b605681968c730bc42f6441d81ba1072312c21505e61842127c65d0c22093c112410b821621b2026c3410099096e11c825a89d7167c25280dd09d5095606c82548b87170c2ee462386060c244c745e38cf60b3a12ac5990e2d01be380812700de0392122c2450b46178a097c5c3025e09541ab84588c43081c5bf46178b020f4230ac95b0c0625a2309c5f3135d18363068953056a25ba306c2ab055e256a304c5a70a09171e24881aa895f0bb4112426f85fa0fa201ec26f007a09aa1f4c0f307d219e2225c3c5095e18d2159c44b12de0acc42a45c584062bf2296c5990a5916ce1e989a28b43180c48d410b821e042c47445618f8a180c40642818ac20a02137c26b04de07821edcd55045504d609a81310045025604a83da8b2f180c47543e984de0fa41354521862e1922137c26b0a4209ba2c9cd550bdd16364cd85538c06272a111c215044515262ab85de8a73180c4a6453386160c4c4c7406f80de0a7a295c311062623aa294caf115be082457b45238af617ea21fc579087d0d4e20485b90b4a0d4a28ec1a900da06aa286c7090c8e0472239c47315f913a65698ad504122b5a037c54900dd138e38d811c89bf313c57e820717e1135611e85bf053912fe0338140810319dc04044998a8a1a442fd44978b7e040a208c41118dd1236348834f1a2e01cc22c447395de07fc599444b85720abc426444384c20a7211ac4cd07a2040c0d481ab0aea16bc08480b1046910fe2b781f4886316ac07d8270811b0f442bc808c8827079c1f7c0b104610f86388817c83ab075417243d7890a184a037c06f1a490f4e30189d680bf049402f43cf823e150a1e5c40311e10ede0eb826a8747133466e43a1829a10da1cec305060e231a1cbc0731a490e5617182d504d90e3e074802281ab06a406a8140821b21344c5810d119d0d4e120821c867b09b4137804703c10cde12085a51a510bbe25384ab11550b9611f8022850f171c143428f851e002c01f8cfd0755010e02181c485af0c141818926858f01141a5429b803a0502148c5930a090a3e1d6868107450a260348d1683a702540e942878b8a1412047c4b5011d09fe2cc843684d31984372415f85fa057a132c33d086d098e341866283cb08dc13741db85fa335a0e1c1850e19029600680a4820316ac0804105897204120d6c2f50ddd068620186ae823b0c3c08e418d894a18920c5c3831b1505f617c863e82bf12d427440778a3e01da0a6c04b0385052e1cf8638827b012c0f2408f99ae066c0478cfe820308f4080885a823b12fc26a411181561b2a071c6e70632038a082c45f0895040e26683190bf9039609383150535038e0d586e6819f16f42ec40cd896e066a05bc5bb1b2d023618c84cd07a217f42bd8d96810f0c640d6408387960f4c24d408185120b1c14340778092047202cc39f0ca900e603380cf02d2050201ac06902b100ce0d8899a8057006c6a74029837e06e4407402583662042004c0430ce1001e01a8585006a02040c48187010600a40eb851d0ce2011c02182650016009402581df0492001c004872d13f227dc4f189ff0a1a0e0409e84130d2618f468486f501c616844f2858d14020a5409d8145028e3432004c009005628d45078ac1152a057c209851101ca0fba015c205102e) (q (ReplayFast.packedGroup 6 0x3d40ab408386560cbc041413b8d9e0c6409d411982321cb4583413b8656008400d832f08f613242de813b08b905861968329096e0fe40acc0ab07b1055e194832f0c41055618c82c4829712dc35441198e8a0de41c28c66820f0bd4674818c8107132c37a40638b060f4202ec31709a900ae25d8026800313941fd8000802716b42ef40018fa6046402e832b0002052c1b4838106f63292000c02b00ba018c1b2801b0026022c0a383ff000100ae03180c700ba020c1c0832b06d20dec65283290056041c18e8c7081070cac194802b00ba052c083831d0105041e009801b00c60d9402e832b065207bc37c85d30ba2116421b84e5020d052e19583290296323c1c38c8a82970dd41b78c9481070cac194878b06de319a02ec01309ee0784031832b0652017464680831952031c061858519560ffc6518b5f0196136c1dd87e881070cac02e8329191a018c1be80c719450176031832900ba031c041405d80ba1e1a08cc0c700c5017603180c700c6006c19481190182030c2c085850d92052c110805c82972d841b38b5c82330cac1948b7a8107020c649836b1961020e1b883671931018e195832900c6020c2c480e18a260ddc1c68383191d020e031808300c61624195832901c204561b483751625020e2c4811480c7018c041411586560ca428b41078e96202c230880480cf1324033400186520cbc3e4873508ca11a426c87c30f7e00046ae81a102c1038658683811639020e195832901062c4458d83671645020e195832901060dcc1bf8c8c81070cac1948c9306da328a03ec32b0652155c04483a880c7018c195832900f22c341b78b0e80f30dec1b48b1880c70e0c031406983960734308406786560cbc4d6406386560ca41c483771915017662b8cc1173208bc3cc405980b20174031838717a6067c5c7406397a2067c5c6405d86de0dc4256405980b2067c5c98b9106ea2e2a02ccbd7179e0dd45ea405793e227d41bc8aa280a70094370804b809606d40d788a28097235c0dd887e8063017432140278c0a18a2000c53b004e002c6928001004e00c401f85d1009600d201bc03700a632ac1b98cb480a70ddc1c48ca6806f2cb4593836f164100d626f8201006900c6013800b0a760d942c48d07005700c46538c9106f632aa013c0270056162401b8b17165a0dec5934037806e0e241c18c96806f32741bf8cb480570004013802b006e2cb4655825f0402316201bc027005600dc1c480010b12329c12f820118a500de0008b2104be2bf40a6803583f62bba015c02b06de0ddc2c48b2680572cb41b985891969009e013802b0b1200c60188c9d06ce32d2018c34d06de1dea016c0ab019500ae013802b192232ac1bd85890ef500ae29d836506bd009e2aa836506920d1c259802701860fe40168585005500b6000842f005a07ec01a8c50805b016460e402781860d942aa8347076a00042e6802719922d9c2c08585198e33142ac850f006e15b43768619005a00c412981c6806f0884016c42f1865009e1b2836f004e15541a3834909660ca429d85d10b9a019c04583f9022205a45b1803717621a3c21a818f080a0f7439480af0e99009e0138bd9088215541a38349006a00b462940378492078c3ac402d869a12cc06085810b0a2e5465d83dd045e1244298893c804f15541fc8346800315542e88c7d005a00041b28027068e00dc585805918ee0dbc1fc8c7a806f0e2419a402798fa002c01f8b0b07120ddc63d8d0b18ed000601685d10b9a321c63e855500022c2c1cf8037004e2f2c033814b076a0e7c01f808b07f2051c63d84d708ee0fc435686c6804f174401680011616016463b855518fa1734643839f006e052c1da803f0882009c0348c4f0faa1a7435683f907d631ea013c08b028e0a8c29b8159189d00062e88c7d004e2f2c02b8c770882014c0ab802d06a21a7c3518d610c4e01f4000811900c609d403ac691189d018e0fe814d17fd015e2e883350a7617342e88555005a009c1c8807918fa2f2c0ab805706760f8c031834915122a2c04183cd00ea10aa041c02d0aaa0e442e685d100f2009c63e8bcb02ae015c1a4853b0676018c21284b315122a2c015808300eb11341ad402b8aaa14ec1ee84ed0c9e0ebc2dc802a80c701e463e8bcb02ae015c1a484b30e2e0d6a02bcc870092012c1388177175e2ffc12b8842806f103420a834900922eba013c02d0ba2009c63b839100e9009e01685d10b9a321c63e85550532313c013840d082a2ebc024834b06920ed41cd8c7b18fa135c08a40278ba20a64627802701c21b0a013c5d10532313c01685d118fa055402b816308ee135c63d810716b6009c03e402d8ba231bc63e85cd190e00dc585818b0d2e189c016877300c62f2c0ab805300f9018e2e8858918de31f42e68c87006e2c2c0c5868d1a721dcc03183630749018e03a8c770532018c62740378ee617342e88c7d082231bc6438037066b162463d40378a220cd421d839918ee11045e58299189e116c01b869a88b70e640318c76866b0cd426b8470866b1444362803799ee0cd422d83b9077600dc6428b5b00122ffa3eac5371a951dce2e88c6f18fa14ec1b287728f1731c41b48c688ef7325c1b48ca68eef0c640d444118822321a3b9c36907062c2c1af8c768ecf07ec579476395de179c576475d8eba2bac58481fb15f1) (ReplayFast.packedGroup 6 0x6940d58131092200cc0e8839e845b02ec116422f89720c9c1918447045e186c16585f4879b180440343a58ad60f1a1d0c36501690e7e04586e8873312440e8436581760d921c8c37d03821ee21bec3ff0fed08be1938323045d0db61908325094e15dc31a43658172022c0a5434586420c9c0c6828d8b3e3512139cd5d08aa1704139422f845e0a32197c2d10bfd0cb631a856b0e221a9c1e342e5811205ca148c4e109050a16265853084cf3204599820118bd094e1298c9f06da32b2129c38506f23242117c325064e19f20e8c03304ce02620e7c1cf160a07f45fc41cf83f6080457341c797ce081c62441af8a32156c011401180220d120cfc01105090456008811482c300441294033802200ca033c01100cd0006008800082b700441484041802201020abc011038d04d6008813480bf004402f408d80220232047c011011d02de00880b6826f004409b40f9802203e20a8c011033d022e008816080c30044030406b80221b42011c01102ad007e0088022803306540cb82d1090a06a2008c7830a0613e40088019039e01ac00f858702b60744060857302a2022c37f800303b20f320a8c0c3018202240a881af096e172424882e283a301ac00f815b0afe0f441b2837c82b7140c27c832d0ae5007e035801f045e056c2c48581074a0f440e8422f803e140c27f80c7018202d42be83e303a313941b2415b83a2073c02d406b87fe25d202dc6e300b6316c0fe8b2e80b7082c0ff8af8806f01e4373401f87fe25d401b836500d607440e783d102b636042c0801f0a521bec160816b09b20bfc0a5805b0f1d01ae1ff803701820d9405a897480b715ac3f240378aca140c27f81d1039e00dc117857d0b0616040f780c1018602d4197800517e230ec5c3839100b601ac60e87b70ed606e4172406b839e0e44002806b019613941f58c32865f073c0e881ef018202d406183a107ea25d2117c1cf18860e7c061832f16d900de01b80c107e2030c2b281cf045e2cf41ee8782845f074411783990f050fc60e881cf17e208bc5c343eb89ae1f9201bc1cf03a207bc1f5858909fe006468380370fa10fae0e781d10aae07ba1e6c7b70f460f343a983e785fa03321f1c1d119a22e741178c6287bb2e741108b86879b06fc0d887f5065a1daa16fc2df092617fa1dfcb5b18f60ef464241598de2056465b8385164d01ae27f806a806b00d46278bff03fa2c2a1d2c1d1039e318c62081fd166d0e861d281ff196e2da41d08ccc874b07441d243af83f6317a1d4cc81189e07fc5ff43a598c6314c5ac83a184420ef43c0439f83a2073c6328c4303fa2ce21cdc2f90c6a15ac28a439984422d621c8c00516aa0ef4620437d83a2073c2c281ef83de11cc5f8820518750d961b28560803f006400f859486d3128c292818c86cf1c3c38a866f0d1618ba1b2c6070c021f2a023c14d008e10da1a8c5450d2217e21a6c56b08950a8e0d381a5090a0a8a0a0c00f001605021a2cd5b057e16fc2bc857b038e176219dc3f90059097e22f825e846b0c2c11a424f85e6093a06ac51d01a90cae0af8344850b35fc19580b482a30a140a8873084bb0aa411c825c825f0afc09743358b3a166c277432f84421e0a142c151050a1c920aec23909d5056e0c385e1063233aa0a9c21509cd05460a881c1037a1d3a0a8c75b03761f120a4c153029205440ad8ba08293054c56d814915b9054e0ae816302a62b62142c1bf0e8508be1178796835f004400f84b7050904560d78d1c81c30d1c03cc0e1074201e408a8b0c865b131c1fb432b81720002194c3fb09c90b961b883e71a8e190a171c1ab05470b440cd4055829a015406542a18b220a1e21185ac84d7032c09e800484bf100425c844884a7048409580668003000420b41d580020752113c00105c9078e00086088083000402041c78002168a09ac0010269017e000805e811b000404641af80020a1a047c001011d02de00080b6826f000409b40f9800203e20cfc0010e5105860008cfe80c30004030415780021412011c0010045046e26485bd0bf100c61b88a5d006101ae035811a82771004054c4a50c55015e02b8ab113f60dcc55440a385c60b54135401b8036219444381b11181020e413800480fb076411340678002028c05440338002029c3824029801e358a013c02700522d841dc8b5c80530ef41df8c92804f32cc5b283bb1935008601488dd006622aa00dc01b036606e4441401b90ee06fc45e400180021fe40cf87bb004206bc12980830fe6019c129802103c61eec27e801b0ffa009c08e85af0f5a0afc0938d250541019e39086b900ce01f4129406784a6008404181e300ce055c0b08501027610c426e40678f76000403387f882af055c129413b87c604ec0e34257898a17e2129c0010ff21cf40e087ba83e3180431a41ef88e607f41058c5e83c712ec3fe41e1964e07f462941cd894a100406e862a8397030400141c78fba0f943e941af8c0a1ff20c7cb17031e2c8209dc32d065204ea0c7c36b1665056637986f0827712dc0ac402180421eec033c1bf0ead00863dd8161004201f40ab8067031e133408187770b5e042430387d30fba1fcc3f783e50972041436b8d30804304ec010801b035e14840a081c70eee1dba0e3c1b90f7506be266819f8f76063e0dc876e83170c6436741698b5e0c5409381f082af))))) (q (q (q (ReplayFast.packedGroup 6 0x854284408799fa0d8c038808681ff055c2eb8555048a008a00cc3ff00321fda046c14d0a5100663aa801901fe023409581c30e921ccc39f845f0e82062c0dc872a838711ac1f8412b89b2135c095846f08ce07040db87b30f82024c3b2412b8e921ccc0dc872b07421cbc0958738811b03fc2518019064e0c9426984d9011a0994384867f030209e412e81c905b211a416586e70112070a13cc4a3064a0c9c00c84d301fe0994384867f03020234206829084cb023426c84a304f2066407a82e90bd616641e582e10f6a1f0413284650f650b8613c840d011a06e4148c111065909e604684d904f206e412e81c905b2063414887a885b30b2c3b8429188be06343d281550ec109763f587690fbe055422f87e2811b135c26c84d309460c8419383250256023412e867f0d4a0f0c04d8679052206343be425d89b2135c095818104ba1e243c9875f08be05543c6419f8632067a046c4a302560c8419383250e121c4433f86a70786026c3c98a9f0cf20604148875f08be0c6416287a5011a167c28f8ace85231b2c3c4427984f21f340aa8291097a1d92148c1550992128c1908327064a1ef43da8765096e07240c0879f0cfe16f42cf86b1083e036436e8cd681ff006407f87f105220b6422f860109ae0b840dc832d02561e2412ec1990d9609743af432d8fbe1da4191c1990d96097616982d1014e028412e42e18f6a04ac3bf42d988ce1cea148c7f108ca117c23380ab05b20a440dc87bd0d961cca16cc0cd05a202ac165873f0e6e0d941f985c70b910b2e0a580ab096e0b2a148c2910d961caa165c0ad01ce0e62148c77508be1dc213cc7c108be1ef207fc0ff0c0212ec2518327064a09e40cc83cb05a20ba42cc82c5052217aa13cc0ff00321fb41e3827885231c2433f81810ed90a1607981f70cf200cc096807f02e509e623486e7011209e407981f70cf205cc096803284f3180425d84a3064e0c940e1867f0e1206343cf81b90ec1070e1908327059606043b08765031a167c38786b5083e03640bd82a7020d03fe00c873b08de11ac3f681b704f2024c0e087b28127132c0af8403096a061407f871719ae10cc0cb85a705a20b6419f82a10352024c09b40ff8996100c07780ff00ca070c09b801f06b20a12032c4cb080612d40c281a703560b8c09b82e100c909e60e08764825715ac1b6401982561d54148837d0fe20e9413c873b0296128c30084bb064e0c9400c8323030206e433f8709065a0ba42f6877f0ad61ed2196c0190646128c19283270976060433f86a50372052c0ca809b07f50c8e0a584a30c020cb41918194865b052c17e832d0ec20d143b8401982520b1437f801905b60b441e642798c0212ec06c840500920e441f5834504f2060439d80f301ce0f8c3b04391896a03bc07a8390880b036420283eb096a068407780ff07231ccc0dc872b09960fd40d3839105c510161908a9104f10fae3de873f037203c4073877107c70fd437f43a58c0206dc3f885f107d60d140e087650f3e132c17e8133019a1ed41f1819b032a122407e83a487c7128c04d83e30efd0fae1f583f183821ef21f5c4a3036e051c3f884bb064e0c940e0815f0eca1e7c09c82f50f561e543bf830f055a08e410a8653058629fa1e3c129058a1bfc16d82d1078e00641e6ccd7014e121c06b83f4878f03c407383f4874b0fd415181ab026e0b7404c4279864e0c94252827906420c9c252841a8723028409b432d896a128c0cb832381360cb2148c12b0ff61ee41ff87f703721fc42de81030ed9098e31f86348267102c09980ed1011097e2bd811a845f16bc081412b8eaa0fac1c8822f03321b2c16982d1014e028412e812b07fe128c25387e68257026c1ff8321064e0c9409587e70ef21e440c084c10ad619fc35283c68257026c1938325097210140c081b90cfe1a941fd4121824204ac019425d879e0fd402f81a4845f0e441f583a5045e127423c847d0946337c148422f8822039c07880d906420c9c117841b0d621adc35d86bd0d4e187c12e809b07fe10141fd82630fcd097607980e701e203641ff825f0ef21e9c1fb859f0f6209743e3425f81e6039c07880d90646097c08483f105470fd4151422f87fe200c3b883f507ee02d43d783cd100e16c4117441187fe0c9c191841110061dc43ef84b9080a00643de81090c0e1e2422486c10c6910461ff84110fce105413187c6882b0ffc19083270cf21e9c2cf87910832350c0be426387fe0c84192809b0f2215ac3ce83c704c61b92208c4b9064e0c8c202867908221afc224810900321d943b086070689104619083270d661c2c20c859f0f421e7c3be86070c69101604d80a701420cb402f8d810fb61e141f1c321064a15ac1e386a70e2218d40f886070f990cb619083250eca1d7c3b4860706590e961c883eb098206041ff8321064e0c941f18cdf0cf2127404d867f0d4a0fec0dc8791074a1f9a1fdc321064a1dfc1d287b487c713040c083e305230ffc40182910f4d0fae1c884b7022202ac66f814b015a039c1cc837d01b20fac1f8c7650c0e0fc21ccc19b05a20fd40d282e3024a0e6402f43f581760fd21fbc701045a0fd605c801e87e30c9c3b880a90ec10fae25c83e3830206e43de82910f3d0d16252834485230c841938325094a167c14843dd80be36021c8c3910e7507461168315096a) (ReplayFast.packedGroup 6 0xa60078317057e16fc6ad835d08f604fc014804b81821a0c001402981920984025819703360b4c152802900c1003e00882c3001e16042bd8583028a022403f827b018205b468386e7084e016446081d911990516064814503ba003437e41458a8a15d44b28145121604ae46e899b05e224dc4be8181025505160b78910801f0044161811b009e0ff42c480c712ca08740ee8445001e002c0a28172843b1b9c10e835703e6345c1a8849909e2002c24282d1068e066c00d802103b215ac6048c3506d6305210ec21d02361b2c37d82df03b21b8c2b589c308c2271a16fc91708c2245210ec01b004205be0ec856b0dc5013e2c585d30ba215442aa85fb0bf20b6c16e848f0922087419f4011802215fc02781471ab60b0a027c35d0b0e15fc008811b009e05bc16f8197032a1214197404f8afe00442c285870192046c1ae82bf071e0d5401b817308ea013c1d544278db6001201bc3ad06b600da15bc2b70572256a008c38f0afe161432580111ab6046c15981f3002e042c5e38bb703fe2f22009cbfb00622fd2008c5870afe0044009811b02f61b2c16fc01b0d02072a009c0130a321b542b940138b0a177a008c57f05be16141c785e1002603d417f80110bba177c2c7866b085a055c21381af0aba126c2fb82e68027177c28c8012889b02fc05a444b837622320d3c08502f5035e37f81f707e9010602f8487090a06a40d382db01760fd402080d6889304f436c40eb848603ac2a141cb84f6072a035c3d7019601ac2fe4437886e256a218c43110d90646451838309520642223c2bf1b31103e48288a3070605fc2074441929a07a44c74437836a23321efc13d0c960f7a21ac31f1a7e0c244a64431837622ca122c2bb062a0912139c2730dfd0b3e11c8509059e17cc33b852e877b00141de8bfc885f0bc4154824f0e4d10ae36589c2884b07644b04175861219c2090c6cb01ea04840ba4423856a041a20fc2af119d107603f801e84df08f41374417811202ca074c0e901ee007a1c1c905013a228a1aec3ff10d909a62b582690c690946286863481530e6c12880a8857b15ac31a809d04d309a438842359a7e1a14332867504690a8e41885b110750a7642485b110d5076e0ec808281db0bf40ed80ed04af00cc0cd41e3992a32c41c18b24820316f412b40fd8bc20c642668d810a3a02d414d814103c602541e840dd9b0208b405a81310066034e07e83f4812f07044ca808f8382023c1d48101020616bc1e884cd0632061c2f084a1012606f426c80b51b02147404b8109092e165406a829b0282034c44f84b5012a078c17382e901ba0a7435889550546267a14ec6bd020a267a06ec92d120625644b689a70616085406e41d1847a0c5c2df82bd0539023e1b68100811708b40e880b9011e0e7c04582d3014e00cc09a85428547167c20e4101838204041d780b50172024c1d084cd063214746c085e107a2025c04a8521028203540f184b5054504060e08100859b0bac0ec84af059a096214fc70b053d09b632383928203269404983a11342119c3838417094224ac480829f042a15ac17c83c907361c3c38881d703b21ad4330895504520bf408082bd047a09b41dd899f0b320d7220bc29f0a1a25aa1c9c11d11290a7e31a8900853b177414f839305390c0e184830312fd105622885d4881710542058822882b06e41d7441183722142205c1c10751101631a888087f71c2c0f843f1847214f21f5c1d907350f8e18986d2839b118c0e64235863208d2150c51f054104de18283071185024e09b8093079b07041e5c1b9104504de04981370382217a1e1c305061224e209bc093037e070440a8607078620da049c137012626541f2899081270ebc09b84db10a206f409c889f0132024c15143a58942127c4304137826e06e40e08823026e070441b81370382217c09b81c1074a181c1e1c09902720ece1d98849055221121d9c26310550e9609b836983820b8e0df8814855b0bb469f426385e2098a09bc137075d019625a84cb00ca029c17142a3933e25ac0ae8954826f26541d2818b10a20db40c589a5097604dc04984d112021c0c23783c8826f026425d899f12aa11ac1b441339a2e14a204cc4cb0266026405380a107ea04dc0d340dd8b3e0ab411c80dd09010266265813301fa0a8c09b83f501310ebe42883a9836e234a1d2c851074306f444f40fd85fa03f40ca409983560b7404c82e286a70d4c2d48022873304bc2464391899211ec1a8437d890a35e20e7c005039e2c0c0fe8c46839f081c3b341c786fa073c0e3429187520e44101820917e1099e1338291161608146274391875e30ea1c0c5e50845004e2c7801286fb073c57a436d8c0226921acc38d07022c3a1a2c5a90aaa177a1a0c45708a604b428342738252132c139403f807e01240b940978abe025c1d94335866a06820fcc48703f10cfe2b18022866b153c1e542918522099a129c309062616aa0c7c253031d02662448098803b0074205848a864f04b4193432d87ca34c2193c123003d0576156815c8103020438e4325894a129c4e0425d86120972190c64913050b8607b80a285b333b40c64291841a171200cc019066909e600c86cc84cb0064305424f8e1618e469e847d049d0976182894a848b08f403741c38966019c1a087ce810f151c043401980320df40df87b88257)) (q (ReplayFast.packedGroup 6 0x3430a803f001e155c0ec80d1000a2ff40b78029018603040018b45025e0ef4110835c80532b84014838906ae071a023c047017a23d415a8904817b011c00680d112c9011e05e827b008e001c09b863b17fd02f60238119017a08241038b32817b04fc15a88f512c202f448f4119808e001c09b863b04ce10e45ff4047800e003430a803f03b2003c068804704f6030406385c3000503460ec82f3056a266c49788d70a5608542b581810ca20894125866107c1011e0068615007e0764003804707fa161c08c813d03be077421c84f10016005468380d0823314a45fd8ae100260d5c0a2816e808f0034003800f01c2011c1ae40e18c2a00fc0ec812f00c204f432581dd08720eb42c5800b002a0d84068c11902dd01862948bfb15c200141ab838b0756009e0688992801f183400740079222003400380c303a601841538137035e1bbc17882a7035e0c7c343870b057e009c1ae4061854e04dc0d786ef05e20c7c343870b0586244431a8060807f16844824007854e003400385890b0a10f401f8137035e1bbc178831f0d121964070855703b5038621e854d054e155c2a886e703e603840f081d911de23f40f4821307123162070c00515de0e24619403f887a0a9c30a800f0aae0afc1ae803f120a266c4c981d90ad601ec5754007854e0034003843903a604dc070818f07fa076e37382bf06ba01ec3398910831f0d5c0f382a7026e06bc15f818f06b906be48281d9027d063e15381370dde0bc418f86890cb224440ec820f00f60eac37340e183a6001c1ab81f31a2e13c400580e107fa1b9c1a3818e81c30eac07086e6808f00340d7400783a6001c0ed813d03be0774278800b008e07f209fc905027e266a0fec2bf06ba0eb4373807b01f700dc07d40278c6a0882003c1d3000e00340ed813d03be0774278800b004e011e1fe8d07031e1b9a013c1dd0672356409e82a7026e0eb43738047006e009c4cd8303020e270a0edc1ef03a70a9c006800f057e0d740d7c03f1345055e2b5899a801f185400782f10b42180c0fe407d842a0b3a007c90505e601f2003c00d0b0e0e3c003800f06ae3494005815707561b9c38c815882af192c30a82bf06ba0eac0ab8719120a076c4c941578b4203440ec807b000a2ba41b88ae281a3180c4dd403f836a165a007c00d0c9616cc0f7400789ea192c1c785870aca003418d82c303e6001c01f816b0df6003c091824701a21b9c01b86990a360d0c06486e90ae618dc17f85e505cd03461d583ad082a113c28d81af0b5a0e040ab403f8c960e3c0f982c30b0e1bec06886e7006e00fc38c40d18aca0034003831b09ea161c1d6851b0ae617942ae8173007e0d2c06880f503a507f64b4894d11d6263c220821507e101f6482892f135e256c46b896f0a5608540c082ce80af190403e891e801f133c27a838f0b961594003800f0dce0d6c02b85d500f214640d78286801f13d41c783ad0a36003c2ea8573035e10a42f282a081070054009839709e2077a006c00d02c6020a0e9c2ff05cd073e04a869482c7030405a4083801a185c092810300c636040418299002a0a640468363074e01e40b741258afe0f42041c00d1b02040c14b829900c6113418c81870bc20a54161818b07a217442dd85cf024a33f42ba85790afe02d41d581d305ce0ba417f86cb010605bc03c813d02c505be484856b1365058e0f785e701fe04ae09581ff04162bea095cc5d03fa2cc207fc763018b2fb41028c368107016c0b1813d006e2424499895d137225dc10a859f158e1422025c04b041207ec62d404b986a080c5f54015843a0054101820d15f1005662d8201165d004e0098015040e082459740159612082c63f401397fa30d41068aea802314a427483570c76004a006c011001a356406180c5002a16142c085570aa2356c08d86e70c1a07cc1ad828f039e0d6c48882c7084a00a200ac011001a356406180c5002a162c2bc857b009616fc07f85d70a520d5c37b800b0e8e0e9c373891102320564041831d0d5d012e2a28528802b15fc1c78d5b03e614a2008c00d1ab2030c00a835d0586356c2bf82210022012c2b588c1036a241200ac00d0186031415f8015009e15d42c0816f121604ac4b042c78ad624420b7c2bf0a8a3564488816f12c9005600680c5018615fc2c2838f0029064e10a82390ca100de01b835903c500de1bd838707122c4a00ac11b032617ec168801503320b1c01b40159ab2006c00a8cfd07561a6437386810105064e01b82c70d320eac67e8363002a05cc0c98198854b03040638002851f2c2463c837318e9088646e81b51335087663f8b09040a31320cbcb250a160dd458c40fb81f62c8a0b1cb2b197e081462b404b95d6058c6174011886e00440da81d9120900460ec88c0801f17541d6828f0e8d00360068581087a162400780110aae15446ad811b0c1a1b9c0f9835b0096073c3ae8029122208845ab81fd15a100a6570837317e90036007800d07fa160c0638029027a077c0ee84f10016341c6ad860d02321b9a0a2c37917e900a66ad85290d221772006c00d001e00a406089651222076400185bd0bb9004e00980048053003c008858b01920984294400f801e00a42c18d5a827f24bc05ec215073500a6014800d83ba09ec006800b017904de47a8961123e098c4ad40619336008409b81070855) (q (ReplayFast.packedGroup 6 0x35641ef400d800a192c135400782260a040d1400192ca268c488800f001a001c000400386ca0192000c2f1033a000c1fc83b5056a076421a86850d0e1a24332865d0cb2004418282150446089404d856504d6275c1f686ab0c66004c4c28019000210c2009c21503b207a41f18231041e060c028401185e20ad421a86870e16063433681d900060fe41da879b129a251418484b30022004c49380190116112c41e4013847205d4009825a802307642b2857f0b0a192c00a8c430a4e30ea000c3150001003e003800d00060fe4301800f00220c5400c8875037622ec000c0ab011600b40a583d7014a01240d480010355006666e8701017e0f5a008c00307f2003c2248603000e14e410a830503b20ad4178800d131e08e400885e70bc605fc52888bb05960b0a008c1d9056a05bc5fe400f8c06001c29c821503b20ad4178800d00060fe42b285850c960894002865b0cbe199432b800f027227740e5801110ea06ec0d688bb0116276a007c6030a72085418281d9056a003c02380d1046208441ab803114ad00364d18911056a001c377800d05e210d434486590d0e1974342866500060fe41da81d9127e0854111824f013615942b3856904d60064471818100d2189411d83ed0d5a09e200cc1eb0466149c10840158e1619b432e82b5049e0b3402b85e905f6086410b802f003218c404f401384b209544a44011857e0182006c3d3000f25940038003002200344d1401187f236040b18103024a185c14c844903dd003600680070026244423d831700060fe422482b505e207645ff81cb00220ab4343865d0446026c1eb85fd0bfe0a4c2c081ee80230ad446381b5002220f2009c00d056a001c31d800307f211245ff82c3009e16042bd854503de02241af84270dcd003615a800705e2000c2b8857f0ade045416b831f0d0e1c2c2b2810705f6003401388c1122a221c0da8111105d001e31e800307f2001c2b28449002624140ec85e7002a0c646c0844d02c6040c30b83d1053215042bc806b01fd00564978905042a0bcc0ec800311ae060418885e3047200a44b7401187f214846ad82bf0021004e00183f9000e159422485e700260c646c0844d02c6040c30b83d1053215042bc806b025603145764013800e179c178800307f215942248015003615941fc88ef118e076400981bb124e223429080ab07ad005600385e70aca005400dc911060a0bc400181d9042a006c014c3170bc20fe46ad852109260f5c055809105fe19ec17382370bc5006e10a81d9060a0bc400183f90892006c46781e90472178c5288a4d0a8a013a00dc215060a0bc40c085e30472261200ac2f100060fe42b2844911de20f446381d90026249c23d8d5b0a420afc0e580118b020f5c05f801080270c1c0c085650472178c0d8821f111a033405582d1168a0f5c29a8b50800f000c1fc8013054e183415b82b51ab6215448285810afe076422480068027268c0018029002a006c01f8305002500fe0da88c68037000c014801b001b0034463402987f236040b18103024a185c0418d6d0892016a00ac015060a006c009c91100060fe422482f503b20854531800517fa194411c801308f6072c02785810289004e00183f908922ff41618013119d006e001857f0ae215bc01380b70bf60b44066801a804f000c2b8857f0ade045418281d9042a009c06682d1016e17ea013c2f50cf6194411c88cf0362226200ac00307f223bc41e88c703b200342248012801b15bc006401387f200145fe804f0b0215ec0a280c3018202241af816d07ae0164071400d8afe15c405b85fb05a206c4066888c800f012c00983990549000e00a800d000e000c21e85810b0a162430a803f0aae154431e81d9000a009c2c6807b00fa00a41de80c3168901f60ec858d0ba20afc1ae856b187a04dc309811680f716342b581188007000c00ac91112ca00344df82f3035e0ad421a86870e1618d2001c007001a185401f82f30b1a000c153860d056e0ad418a835d125e26bc3808cdd00de0854189856b017e121411b82d30336103a001c00d0b1a00fc001807b0c9609ec21c856b002901ee006858d007e15ac001800d007e18540ec800717fa161c1c7811900f60d7409b89a280f7001c006870101820382001c00d0b1a185401f8007000604f432581df03ba09ec21c84f109e6002c2b58615007e0bcc0ec807b00fa24bc4d7896f0a6608540f48a75059d01ee15f835d0afa162c1fe80271a0e01ec58f8b2f06d62c5203ec615001e188c53a80bc8007163401f856b01b600fc0ec807d00060ff40638157004d000e06d803f03b204fc0608139000501f60ec8a6305e605bc49789af12de14cc03e416f83b2298c31180d1008e35b42a281170be630f20abcaeb186a016c1bc8357182904fe0ec80050b1604fc0a2cc3500b60d5c1308c1500622e0209fc1570ad6154a06dc03f05e607642b2838f02320afc1ae8137133624bc10a82250cc6198430e871102fa167c4d4808b1146036c0c841378c0606ec45d808b0272276c0d689dc82330bcc0ec81f301a224bc4d7896f0a6608540f48a4d059d03460ec8623001e293405ec603008f0bcc4a68193131d003e3018440800f011c21e85850b12001c00780bd0caa268a05ec137190a2ffc63d81d912160efc1dc85570aaa0f54637400f808e10f42c28589000e) (ReplayFast.packedGroup 6 0x1c22009c0510096003c0268029064622c402d8013037e240a009c30f02fe00a40df899900260854496405b82fe24644e4811512950136014805b023a1c6c0268239061e0a7c01480510646003c385806902fe23fc312892880d31d4444e405b805201340078051064622d40bf8907133a0454498404d801e014419182f1005203f415481bf111222b4131888e80971bfc05d80b901f204a417280a8802b0afc06f400f806a01440078015009a260c02d82cb006a0144014800f002a01344ea890f009606fc4d0404b80962284037872280b7014402680151279013605483f300b5005601a8051001e00a41658015009a01a447c889502fe10ec0df80e480d30c4c17a84a3076a08e42d8811d0e361c7438586770bda17ac2ce859b01d222140bf80690c22086c2b686eb04ca07b4155828281d3047438d83e302fe03f444f404d8596222c0df892a802b00540df89a4802b0b2c45a400f89663374380822d024e124405c801501d6003c00f80f9010a013202dc2c50dfe0b6c02d40a9880609ca03ec2eb01f9014603e80511b02047c05a83f501e2021405480e9020a05ec153899f04c62432082c07d059602a44de40e9927602a6028802907460554054893d06422682054c0511b0200a4084818d0e121af4117810480df1a2c074405180fa0f1c054890d139a01f402880a900de0b2c4e88117020e1c2208bc1f1132d02a6028890100a201f41e389a100a201f40378029059602a410a811707d625e208bc029134a0b6408e40a99256014603e8051121a01bc01482cb078e02a44c3894313820aa413140a980de00a416580a913020bac15480fd04c62712054c2eb128e03f4492405180fa0f1c028890f00de23e401482eb005e244a028c07d00de00a41e3805106420f1c49e405180de00a4165845f0802014410a864912f202a4131405180de0b2c4a089351246014408e406f99ba08b418a82bf090a01bc169824304ad037e18a80de822b085418580128227085400941078c8e04744c040fd855205d206fc12702f201bc042824307ed01f601480fd037e01f40aa80df133d01f601480fd037e24ac03e899f0272037e0df80df134203fe22f813a80fb06fc4cf802905ea06fc07f82c506021bfc05889010052041c333807d12d503fe4cf817f01fe039448041078e16063207fc971120e0634185823902a503f644f8029111622bc077c305084503a615482ac81cb25ac4d083e309c500d61248035011d038e04b80b386d2214201ac035049200a201ac035007b19e405380a101e60bf4160803d016500d601a807a8103020408e4035836e06e401a885081c30b0420b40358582038433c80f305fa037405380a100e60fa40ea807f006903860dc8074807b01fc0ea803c81bb0aec137408387fa020a06dc4051125025604a822681a3181c1b640cf86e632a2015cced005501560618054818b13ec19e403584ce071401a408f8052023c208808f079a207a047c1c1036e1344024808f11a103060fb80f30cf202840538033064e01fc0b840bd8aa216042c281f5004502962a88150813f1c2438881670cc208dc1db822a8123025c43140838aae02241d585dd06c605da03ec2150c8901ee04188d280c3018401488e103722682030c02900c201ec0dc807d010706fc43e407d850a024a03dc1b9037e0f9c43e40618052234c0308093050a01d60d9889e80c300a446981b300c101ae01488c5037224aa033c5570031019612f80cf023615e41a9404987ce014a014c049005224aa027c08b06ca03bc0d284bf01910126024802912a901260248059009200a44288065009e0e82032c099074101260148049134a0db40338065015e0b04122831302fe25ac4cf89010b62047417b82150e361c74308861b020a09f413b80751911019e01f89a080cb010444f404980520124428809700c30f9c44f4049805206f4428403192d604e44d04029806200a448e40478296067c0248125067500a601880470052181c03083a312a223cc157826280c301841d1894f02860abc11a40618596017e17f8026805300c4014805f008e00c40df83051122257c1e382f111e60854131863507361c24332806103f60fbc380406192ce258c017895080bf011c1658031037e224202dc0bb01720f3c07c81c307e901461fd871a808f00c40e08844806300c402380570082014202cc2c10632133405a8d810a3a02e408f80e9034e007a02bc097106d01460df888a808f00c40df83e7111500c601884cd0632011c05a8d810a3a02e4074805f010a08fa023c0470126013c04b82e2809f037407e404b872622c2018c607037e012c02088b5009606fc0188041110900c602582f1007e0b0410a8041037e0c14458804f0e3e19a40178895047a00c4380404f805605a41c9404b838221bc0e0882b0382011c1b482fd02be024c10a82ed094612ec42f886b10d218d42b582630736117c20087090e1e1c4415381d70792191c35a8661005608a414e83bb0c5a0592023c3e706d1010666f8679014e0284020403f81ae03dc06b8129010a05ca018c41301c900be1578174805b07940b340298c0a259a013c1870bc20c641e88103016a073c6c0401389560bcc04e80130c6a1c2438981670c3a093200dc3fd075900661fe83aa802b05840758066802715ac04e83db0c6900462c98224801f)))) (q (q (ReplayFast.packedGroup 6 0x22da022c003126d00ee001888c8073000c4974037800621b201ac003135d00ce00189ca8063000c48d402d883614b420c400180060002013c0270057000c459402980060ffc000402783620042012c0fb006e00940f1837f193100961c5870c803f000c4db401d8c0605d200dc003139d00660018910802b000c4c240118006238a003c00313ad00164d18003802206fc0e08005102a001400881c10372012c003802b003200540028011038220dc4358003027221a43248848803300142054015800e0092008c015037a004200ac89f000a001c00a80290056004401283f90032267c0ae8030800b001c00240198006012200ac3a9002300e4003c0d100221344003809303161b3c16880cd00a5001e003801a8023001c02280110c0e2552008c607003a0054003801108f6006a008c01d000e006406682d10c0e1b3c00840198c0e0062008c01112d9006626c801d000e01144b585e1002213242de825f02361b3c2bc82d1021a007c0fc8457072200640cd8409004600ec019401f8d9e0b442648123025a00cc0cd8195090e05ac037806a80232354496890303020bd4008401d800e062c00dc607134100460ec8215061608e415586510bce178a003c00701a100360438102800f00340dc800700ea0036003800d0c0e234a006c0290492017a003c0d10c0e001c0068047075d001e006804707f202ac05681c9019a052c16982d105aa039c03480b10022181c00340138b76148a003c8d3125625ac003895480230afc6ad85bf0885003600686070035003630384a3001a00a41918041004e0ba44958995133e24042cf82150ad60042006c8d30302128c26d800d0cf2057c17e80f301c20074160809b0dce0c444ca899f12020ccc10a82f90ad6027c2f783c50b3200b4352400d89b210ec009808900ce155c0068c21027a1bea009c4d90bc206143738035096a066403886cb00260b4405080a71ab2123c24a84070bfe17f424c801f0af615e40ad803b80fe155437d403589b2128c4aa8995133e167c199840108321ad4387817d1201004e00986ca804b00d401d804d005606dc0e0802507ce2322012c00500490136014803b806a073421d81b7038200ec469802b07f200144cf8049819a0b440a580ab009d00ee01a81bd0382227a01cc00510a100d601a802b000a13440148049103a06e44204035805600d41fc8039000a214400283ca807300ac06682d505a2052c06c80ab0876001407f804d180606940648039007604d2026c36510d100d600280b28057001401581b90037006c428402b80f6001400d804b005602040028057003621a407788508057001400d804b0056001400d804d006a0144430884f0786108a028c00500362144041882a806b20e4419883f06120ad42cf85da8057001400d804b00f6023c002801b0116014403e8035005501f6433884f00fa211a01ac03500360ecc428402b803620fc00d802b10690206002801b0096024c040808f903e208440c881b01070ad41314081896a17846c0808b016a133418c829b017603541cf828b07a100ae049801b106620a4151802b0c690146049801b1076214c416805104ba212c10a856b085d012e0258029103901ee00280e280ef02240bb406f8a9202240068077010501ae2de83410235001e0f482390556001a030c5b10101016e2aa80bc800f0c34003405181260242026c3a506b9012e124808e808b0924030401d849201aa00dc147012d00660c4801c802307640084005800a0144480400f811200362ab801a800b012c006804d008a01444cf804d00b6014400780350c6a15ac38887130d4e1ae403d86e701120ff42ab8019088e006c09e834f0df6135c00281d912a90136025805b00a2003c01a86350ad61c4435380a9009a02241fe855700360cc409e806f09ae00141e2809b0d9607644ab406f8112155c0378018809b037c31a870f0cde1b9c1f280db079211944d380f500e21ba44b6809b069a0134198827e81bf12e425e88d481b70f944648959097a11941e440a980b618d438986b90e221a9c2b58051001e00d403d86e701120ff42ab801b066204f406d80a909ae1a4a054c4a1015210044d040db8112155c00d813d0032256422f806e809b0bcc0ec804c80b70144006899480a306e402881b9006a003c465805b09420bb42b582b503b216d4164839a81530a3431a407b87ca1284199832d08fe0f02022c0f503421ba402280a1066a0c9c172405b8372003402d4071857e0482037c3570df50136155825a801b0134480804b02220134251814b01b2003c01a83f912aa003426b806f0662267c2cf818d1a861082037c0ab015a052c07380cd05aa0fe403484b706760f641d8801f00fe01c42c283a702b21b9a006c04b015600d4006404d80960334174814b01b20444007804d0372003c46f404d809a167c0c682b506cd01360dc804c80d3300c20e80c880b7003c46d4051801e22fa026c035119500360ec800c8097003c00a81b900f5005644f81b300f5004e07a84b511e210cc2d383d4801f003c0288323006a017a007c05b009a004c007805100960c8c00a897b131a23ec037889680b70134028804b064606fc458404d809a004c007801500b601a44bc88f700df00a40bf825302262482034c1bf0099016e0df8970809b004c00780510646005444d80db04da) (ReplayFast.packedGroup 5 0x3142bf81510b7617e4242849107b2030c00480990a51005e006800f0002021c0488059002e00f416080210ad602d407a80330362017406840178582015c06a806b00d207a415781b1110a072407980e10656017c03980811889003600b809100ca00dc0b18063001900de01b801f803e029a01bc00102be014a00fc09f036a02a200bc09100ca021c206803707fa018c06383f90b12038c00b80e7029202343078bdb179a007c56e4037800a0244027807f006d013e0328163001b185c006804e816b1034040814f188a31b41c781f2810f001400081d1010d01be0dd806e81670c5411680ed090a06a40d58131017e034a00fc385003d02b6230801e80cb02b400080ad00ca0b040c58102815b04042de84b101fe0ca467281f8811b11b400f40678112155c007806706ae023204cc54b0a7e01e2012c025075a007a04ac2dd0bfd013e1d580cf003d012e178804f0096013444282ef061215ac15c85b480f30e9c03c801e81030ccc00fc3ff003d01b60728074806702ec0f4803a803b0bf404c8187003a17846c080b5063201b41e881410536025200ec03107ce007405880b300d602b406f84a70ad6180c06d85b4803b00c406d801c80630bc417c8056803b02641f3815f01ce02040188075003a00ca018c09907ce057c07380810062024600280878c06001a018c0310216015a018c4a701be16d40ba856b00610206041808701220c9404082f10562037c2b586a080db360403680b4819f041408380cf02122c6a085c2510069042608383711651041e08280cf070e0dbc58e40cf87160e240674105832e142c1c683771949040e073800500ff06d4008405d83ce07a402e807e81ff130c2298487096103f60d8802a81f706ec01b40b9806e06ec0154029816a02e41ee80f7005100b60eb802c81f30abc05d40f5807207a405840f1800603be17885b481d70abc059404f809e180c02640c58b6e169419b82410bae0b44062400380060e72074c003083d039e001835c81cb000c1c140e38006042a06fc0030c45036e00182b281b3000c16b40d5800623ba068c003118d033600189be8193000c4ec40bd8006249a05dc003113102ce001897c8163000c4b740ad8006263a055c003138502a600188e6814f000c43840a18006262204fc0031351025e00189448127000c4ed40918006245a047c00313a5022e00188b8810f000c4e34083800626aa040c00313b901fe00188ce80fb000c46b407b8006215203ac003133501c6001887280df000c43a406b800623f2034c0031181017e001890a80af000c482405180062452027c0031145013600188ba8097000c45540498006)) (q (ReplayFast.packedGroup 4 0x35c008400b800a00040e4800b002a0914013400b84ea0fe4005814d001e0154012400f8b0a010c065400b80020b0400783f9001a103405182710b4a016c0058cdb002e0d5c1448078802f0024148400b80160214099400f8112003c03b8557029a1934294401387ce0002006c00d0002004c00d815f01720012009c2c1015e030401f8012801b000400b801f001a0014015824501f5007e000815f01ba02cc00f401780120004018801702be027c028809701420324157817504c6024c055803d008e007a00bc031001200040068023002e02bc02c80a1019200bc0494017800200340118015001200c406d8017006601c40dd808a806705d4037804c8047002400080b1013e020c07a80af01b601ec0878061006a005e031804e801b003400b809e801b003400bc0af00a5003605481b1009100260008091001a02bc02c803d0012004e024809f036202a2004c0870012001415780148013000400680af058200240098067029d004e0a680010122003416080c5015e0fe400b8013087e0d1416080b70bb9004e16e8395002616a40a880230af2162a00bc2c10aae155402d82e1069100260488001001a0b04062801707f200242c080a500b60df404a400981220fe4006800f00ca00242c580cb0dbe030c03c400987f20004048800d0582) (q (ReplayFast.packedGroup 3 0x2400081d1001602cc0dd804a80170ae4078856b0199000e00380090002000c018800b00ea015c03e856b0c6a1c4401c8661042a08a403680410039002e001800b01d2002c00380090002036c0758041001e0abc05e82bd0175003e157806a80170034252800901b203bc005856b0031002e00380cc80070064001800700120004002800b01b603ac13481b1013619e407c400b84c60332001c019033a001c00680090072000c02280bd094a0abc2b580ee800f001400380130171001e00480310016003c0028001002e00441228029002a00bc0034017800a00040e480fc801f0014000800b0392023c07e800101ee) (ReplayFast.packedGroup 2 0xffc0008003001603741228019000e00142b58020800b001400180010016091415d80dd001a129400c8007001218e438780210d6a04bc0338081001e00ec0458215080202b4016839a801f06c404e826901a1002e00380e7001a129400c80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19913 : (runProg 6 (evenMask 217) (s19913,get4 s19913 0) p19913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h72 h80 h84 h88 h103 h108 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s19913 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z997 20),Z6022,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u45 Z2084 45),Z7522,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u62 Z3267 62)⟩,⟨⟨(R u72 Z174 72),(R Z5090 u86 86),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1381,(R Z6506 u108 108),Z1381,Z1381⟩,⟨(R u45 Z2308 45),(R Z7722 u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3595⟩,⟨⟨Z504,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),Z504,Z504⟩,⟨Z1553,Z6830,Z1553,Z1553⟩,(R u113 Z2515 113),Z3857⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5680 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1832,Z7090,Z1832,Z1832⟩,(R u120 (R u88 Z2873 88) 120),(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4928,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6138,Z1114,Z1114⟩,⟨Z2162,Z7540,Z2162,Z2162⟩,Z3351⟩,⟨⟨(R u72 Z275 72),(R Z5142 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1410,Z6570,Z1410,Z1410⟩,⟨(R u45 Z2331 45),Z7761,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3649⟩,⟨⟨Z541,(R (R Z5521 u87 87) u96 96),Z541,Z541⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6855 u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2557 113),Z3885⟩,⟨⟨Z741,(R (R (R Z5726 u39 39) u96 96) u103 103),Z741,Z741⟩,⟨Z1863,(R Z7181 u108 108),Z1863,Z1863⟩,(R Z2970 u60 60),Z4435⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4980 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),Z6254,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z7560 u128 128),Z2198,Z2198⟩,Z3427⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5217 u86 86),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u124 Z1455 124),Z6662,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2395 45),(R Z7823 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3719⟩,⟨⟨Z562,(R (R (R Z5565 u39 39) u87 87) u103 103),Z562,Z562⟩,⟨Z1756,Z6918,Z1756,Z1756⟩,(R u113 Z2612 113),Z4099⟩,⟨⟨(R u16 Z796 16),Z5796,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1945,Z7314,Z1945,Z1945⟩,(R u124 Z3033 124),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5022,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1344,Z6378,Z1344,Z1344⟩,⟨Z2244,Z7625,Z2244,Z2244⟩,Z3531⟩,⟨⟨Z481,(R (R Z5286 u39 39) u103 103),Z481,Z481⟩,⟨(R u93 Z1492 93),Z6795,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3769⟩,⟨⟨Z581,Z5620,Z581,Z581⟩,⟨Z1815,(R Z7009 u108 108),Z1815,Z1815⟩,(R u113 Z2720 113),Z4203⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5958,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1976,Z7491,Z1976,Z1976⟩,(R u109 (R u93 Z3147 93) 109),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1004 20),Z6050,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z2121 109),Z7526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3317⟩,⟨⟨(R u72 Z185 72),(R Z5101 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1385,(R Z6530 u128 128),Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R Z7732 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨Z512,(R Z5468 u86 86),Z512,Z512⟩,⟨(R u29 Z1557 29),Z6834,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2523 49),Z3873⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5688,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1836,Z7122,Z1836,Z1836⟩,(R u120 (R u88 Z2885 88) 120),(R Z4343 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4952 u86 86) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),Z6158,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2179,Z7544,Z2179,Z2179⟩,Z3372⟩,⟨⟨(R u72 Z286 72),(R (R Z5157 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1414,Z6580,Z1414,Z1414⟩,⟨(R u45 Z2338 45),(R Z7776 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3677⟩,⟨⟨Z545,(R (R Z5533 u87 87) u96 96),Z545,Z545⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6863 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2577 49),Z4054⟩,⟨⟨(R Z773 u80 80),(R Z5733 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1868 u108 108),Z7207,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2987 124),Z4467⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4994 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,Z6282,Z1307,Z1307⟩,⟨Z2211,(R Z7581 u108 108),Z2211,Z2211⟩,Z3463⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5236 u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 Z1474 29),Z6678,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),(R (R Z7831 u108 108) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3729⟩,⟨⟨(R u16 Z566 16),(R Z5572 u87 87),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1762,Z6950,Z1762,Z1762⟩,(R u113 Z2616 113),Z4119⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,Z7347,Z1950,Z1950⟩,Z3044,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5029 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,Z6406,Z1353,Z1353⟩,⟨Z2253,Z7689,Z2253,Z2253⟩,Z3540⟩,⟨⟨Z488,Z5298,Z488,Z488⟩,⟨Z1500,Z6800,Z1500,Z1500⟩,(R u49 Z2490 49),Z3799⟩,⟨⟨Z593,Z5646,Z593,Z593⟩,⟨Z1820,(R Z7026 u128 128),Z1820,Z1820⟩,(R u62 Z2752 62),Z4219⟩,⟨⟨(R u20 Z941 20),Z5978,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z2052 u8 8) u39 39),Z7495,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u62 (R Z3180 u61 61) 62),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4910 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z6082,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z2150,(R Z7532 u108 108),Z2150,Z2150⟩,Z3323⟩,⟨⟨(R u65 Z226 65),(R (R Z5119 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,(R Z6541 u108 108),Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z7740 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3635⟩,⟨⟨Z524,(R (R (R Z5483 u39 39) u86 86) u103 103),Z524,Z524⟩,⟨(R u29 Z1567 29),(R Z6841 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2530 49),Z3877⟩,⟨⟨Z696,(R (R (R Z5709 u39 39) u96 96) u103 103),Z696,Z696⟩,⟨Z1847,(R Z7145 u108 108),Z1847,Z1847⟩,(R u113 Z2927 113),(R Z4351 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4967 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),Z6194,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2183 u108 108),(R Z7548 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3380⟩,⟨⟨Z300,(R (R Z5166 u39 39) u103 103),Z300,Z300⟩,⟨Z1419,Z6608,Z1419,Z1419⟩,⟨(R u109 Z2359 109),(R Z7797 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3707⟩,⟨⟨Z550,(R (R Z5541 u87 87) u96 96),Z550,Z550⟩,⟨Z1712,Z6871,Z1712,Z1712⟩,(R u49 Z2587 49),(R Z4078 u96 96)⟩,⟨⟨(R u16 Z780 16),(R (R Z5753 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u109 Z1906 109),(R Z7271 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3018,Z4495⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z6357,Z1321,Z1321⟩,⟨Z2235,(R Z7604 u128 128),Z2235,Z2235⟩,Z3501⟩,⟨⟨(R u65 Z440 65),(R Z5259 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z6720,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z7845 u128 128),Z2435,Z2435⟩,Z3737⟩,⟨⟨(R u16 Z570 16),(R (R Z5590 u39 39) u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1787 u39 39),Z6956,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u124 (R u120 Z2659 120) 124),(R Z4148 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5822 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1963,(R Z7363 u108 108),Z1963,Z1963⟩,(R u124 Z3087 124),(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5037,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R Z6422 u108 108),Z1357,Z1357⟩,⟨(R Z2263 u60 60),Z7697,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3569⟩,⟨⟨Z496,(R (R Z5432 u86 86) u96 96),Z496,Z496⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6807,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2506 113),Z3823⟩,⟨⟨(R Z612 u80 80),(R Z5662 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1824,Z7054,Z1824,Z1824⟩,(R u120 Z2772 120),Z4227⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5996,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7500 u128 128),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3211,(R (R Z4627 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4922 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),Z6114,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2157,Z7536,Z2157,Z2157⟩,Z3328⟩,⟨⟨Z244,Z5133,Z244,Z244⟩,⟨Z1406,Z6554,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R Z7748 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3642⟩,⟨⟨Z536,(R Z5498 u86 86),Z536,Z536⟩,⟨(R u93 Z1595 93),Z6848,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2553 113),Z3881⟩,⟨⟨(R Z720 u80 80),(R Z5719 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1854,(R Z7153 u108 108),Z1854,Z1854⟩,Z2946,(R (R (R Z4392 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4972 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),Z6222,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),Z7555,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3390⟩,⟨⟨(R u72 Z328 72),Z5178,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u20 Z1430 20),(R Z6634 u108 108),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2383 45),Z7810,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3713⟩,⟨⟨Z557,(R Z5558 u87 87),Z557,Z557⟩,⟨Z1735,(R Z6880 u128 128),Z1735,Z1735⟩,(R u113 Z2602 113),Z4087⟩,⟨⟨(R u16 Z787 16),Z5769,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1936,Z7310,Z1936,Z1936⟩,(R u124 Z3028 124),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5014,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1328,Z6366,Z1328,Z1328⟩,⟨(R Z2239 u108 108),(R (R Z7617 u108 108) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3512⟩,⟨⟨Z459,(R (R Z5269 u39 39) u103 103),Z459,Z459⟩,⟨(R u93 Z1488 93),Z6748,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u16 Z2454 16),Z3762⟩,⟨⟨Z575,(R Z5602 u96 96),Z575,Z575⟩,⟨Z1800,(R Z6970 u128 128),Z1800,Z1800⟩,(R u49 Z2682 49),Z4165⟩,⟨⟨(R u20 Z894 20),Z5838,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1972,(R Z7376 u128 128),Z1972,Z1972⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z4590 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z5062 u96 96),Z141,Z141⟩,⟨Z1368,Z6434,Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z7707,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3589⟩,⟨⟨Z500,(R (R (R Z5446 u39 39) u86 86) u103 103),Z500,Z500⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6813,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2510 113),Z3852⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5672 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1828,Z7086,Z1828,Z1828⟩,(R u120 Z2815 120),Z4235⟩,⟨⟨(R Z988 u87 87),Z6006,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z7515 u108 108),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R Z3258 u128 128),(R (R Z4632 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4655,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z998 20),Z6034,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z2110 109),Z7523,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 Z3268 62)⟩,⟨⟨Z176,(R (R Z5091 u86 86) u96 96),Z176,Z176⟩,⟨Z1382,Z6510,Z1382,Z1382⟩,⟨(R (R u45 Z2312 45) u61 61),Z7725,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3613⟩,⟨⟨Z506,(R (R Z5458 u86 86) u96 96),Z506,Z506⟩,⟨(R u29 Z1554 29),Z6831,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113),Z3861⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5681 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1833,Z7092,Z1833,Z1833⟩,(R u120 (R u88 Z2876 88) 120),(R (R (R Z4338 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4929 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),(R Z6142 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2170,Z7541,Z2170,Z2170⟩,Z3352⟩,⟨⟨(R u72 Z277 72),(R Z5143 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1411,Z6572,Z1411,Z1411⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7769 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3651⟩,⟨⟨Z542,(R (R (R Z5524 u39 39) u87 87) u103 103),Z542,Z542⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6856 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z3886⟩,⟨⟨Z750,(R (R (R Z5727 u39 39) u96 96) u103 103),Z750,Z750⟩,⟨(R Z1865 u108 108),Z7202,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z2975 124),(R (R Z4438 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4981,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R Z6266 u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z7563 u128 128),Z2199,Z2199⟩,Z3430⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5226 u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R Z1460 u84 84) u96 96),Z6666,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2409 109),(R Z7825 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3725⟩,⟨⟨Z563,(R Z5566 u87 87),Z563,Z563⟩,⟨Z1759,Z6946,Z1759,Z1759⟩,(R u113 Z2613 113),Z4102⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5797,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1946,Z7315,Z1946,Z1946⟩,(R u124 Z3035 124),(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5023,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1347,Z6381,Z1347,Z1347⟩,⟨Z2246,(R Z7626 u128 128),Z2246,Z2246⟩,Z3533⟩,⟨⟨Z483,(R (R Z5287 u39 39) u103 103),Z483,Z483⟩,⟨(R u93 Z1493 93),Z6797,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2485 u80 80) u128 128),Z3774⟩,⟨⟨(R u16 Z583 16),(R (R Z5626 u39 39) u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1817 u103 103),(R Z7015 u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2731,(R Z4210 u96 96)⟩,⟨⟨(R Z933 u84 84),Z5962,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2030,Z7492,Z2030,Z2030⟩,(R u109 (R u93 Z3150 93) 109),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4676,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1005 20),Z6058,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z2122 109),Z7528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3318⟩,⟨⟨(R Z191 u84 84),(R (R (R Z5107 u39 39) u87 87) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1388,(R Z6532 u128 128),Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z7733,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3619⟩,⟨⟨Z518,(R Z5476 u86 86),Z518,Z518⟩,⟨(R u29 Z1564 29),(R Z6838 u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2524 49),Z3874⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5693,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1837,Z7137,Z1837,Z1837⟩,(R (R u120 Z2887 120) u128 128),(R Z4345 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4958 u39 39) u86 86) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1120,Z6170,Z1120,Z1120⟩,⟨Z2180,(R Z7545 u128 128),Z2180,Z2180⟩,Z3373⟩,⟨⟨(R u72 Z288 72),Z5160,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u20 Z1415 20),Z6582,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7781 u108 108) u128 128),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3689⟩,⟨⟨Z546,(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),Z546,Z546⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6864 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2578 49),Z4055⟩,⟨⟨(R Z774 u80 80),(R Z5738 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1869 u108 108),(R Z7208 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2988 124),(R Z4471 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4996,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,Z6286,Z1311,Z1311⟩,⟨Z2212,Z7582,Z2212,Z2212⟩,Z3469⟩,⟨⟨Z406,(R (R Z5239 u39 39) u103 103),Z406,Z406⟩,⟨(R u29 Z1475 29),Z6682,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),Z7835,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3732⟩,⟨⟨Z567,(R Z5576 u87 87),Z567,Z567⟩,⟨Z1763,Z6951,Z1763,Z1763⟩,(R u113 Z2617 113),Z4124⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5810,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,(R Z7352 u128 128),Z1956,Z1956⟩,Z3051,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5030 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,Z6410,Z1354,Z1354⟩,⟨Z2255,Z7691,Z2255,Z2255⟩,Z3563⟩,⟨⟨Z489,Z5306,Z489,Z489⟩,⟨(R u29 Z1501 29),Z6801,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2491 49),Z3810⟩,⟨⟨Z594,(R (R (R Z5655 u39 39) u96 96) u103 103),Z594,Z594⟩,⟨Z1821,Z7029,Z1821,Z1821⟩,(R u62 Z2754 62),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u20 Z943 20),Z5986,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z7496,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u62 (R Z3181 u61 61) 62),Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4911,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z1014 20) u24 24),Z6090,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z2151,Z7533,Z2151,Z2151⟩,Z3324⟩,⟨⟨(R u65 Z227 65),Z5129,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1395,(R Z6542 u108 108),Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R Z7741 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3637⟩,⟨⟨Z531,(R (R (R Z5487 u39 39) u86 86) u103 103),Z531,Z531⟩,⟨(R u29 Z1568 29),Z6842,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2550 113),Z3878⟩,⟨⟨Z714,(R Z5712 u96 96),Z714,Z714⟩,⟨Z1848,Z7146,Z1848,Z1848⟩,(R u113 Z2933 113),(R Z4367 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4968 u87 87) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),(R Z6206 u108 108),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2184 u108 108),(R (R Z7551 u108 108) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3382⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5167 u39 39) u103 103),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u20 Z1421 20),Z6610,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2360 109),(R Z7798 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3708⟩,⟨⟨Z551,(R Z5546 u87 87),Z551,Z551⟩,⟨Z1723,(R Z6873 u128 128),Z1723,Z1723⟩,(R u49 Z2589 49),(R Z4079 u96 96)⟩,⟨⟨(R u16 Z781 16),Z5756,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1920 u103 103),Z7285,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3020 u60 60),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5006 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,Z6358,Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R Z7611 u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3503⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z6734,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2442 16),Z7846,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3739⟩,⟨⟨(R u16 Z572 16),Z5593,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1788 u39 39),Z6957,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 Z2662 124),(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5823 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1967,Z7364,Z1967,Z1967⟩,(R u124 Z3093 124),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5042,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,Z6426,Z1359,Z1359⟩,⟨(R Z2266 u60 60),Z7699,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3570⟩,⟨⟨Z497,(R (R (R Z5435 u39 39) u86 86) u103 103),Z497,Z497⟩,⟨(R u29 Z1505 29),Z6810,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3830⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5664 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1825,Z7082,Z1825,Z1825⟩,(R (R Z2785 u86 86) u126 126),Z4229⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5998,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u72 Z2069 72),Z7512,(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3216,(R (R Z4628 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4923 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),Z6126,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2158,Z7537,Z2158,Z2158⟩,Z3333⟩,⟨⟨Z247,Z5137,Z247,Z247⟩,⟨Z1407,Z6558,Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z7749 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3644⟩,⟨⟨Z537,(R Z5502 u86 86),Z537,Z537⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6849 u108 108),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,(R u113 Z2554 113),Z3882⟩,⟨⟨(R Z721 u80 80),(R Z5720 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1856,Z7165,Z1856,Z1856⟩,(R u62 Z2953 62),(R Z4401 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4973 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1261 29),Z6226,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R Z7556 u128 128),Z2189,Z2189⟩,Z3412⟩,⟨⟨(R u72 Z331 72),Z5186,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1442,(R Z6642 u108 108),Z1442,Z1442⟩,⟨(R u45 Z2385 45),(R Z7814 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3715⟩,⟨⟨Z559,(R (R (R Z5559 u39 39) u87 87) u103 103),Z559,Z559⟩,⟨Z1736,Z6887,Z1736,Z1736⟩,(R u113 Z2603 113),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨(R u16 Z789 16),Z5782,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1937,Z7311,Z1937,Z1937⟩,(R u124 Z3030 124),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5015,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1329,Z6368,Z1329,Z1329⟩,⟨(R Z2240 u108 108),Z7618,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3527⟩,⟨⟨Z471,(R (R Z5277 u39 39) u103 103),Z471,Z471⟩,⟨(R u93 Z1489 93),(R Z6757 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u16 Z2455 16),Z3763⟩,⟨⟨(R u16 Z576 16),(R Z5603 u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1812 u103 103),(R Z6991 u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2713 113),Z4170⟩,⟨⟨Z908,Z5846,Z908,Z908⟩,⟨Z1973,(R Z7377 u108 108),Z1973,Z1973⟩,(R u124 (R Z3102 u108 108) 124),(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5064,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1370,Z6438,Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z7711 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3591⟩,⟨⟨Z501,(R Z5448 u86 86),Z501,Z501⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6815,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2511 113),Z3854⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5674,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1829,Z7087,Z1829,Z1829⟩,(R u120 Z2818 120),Z4236⟩,⟨⟨(R u20 Z991 20),Z6008,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u72 Z2074 72),Z7516,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z3259 u128 128),(R (R Z4647 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z999 20),Z6045,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z2115 109),(R Z7524 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3274⟩,⟨⟨(R u72 Z178 72),(R (R (R Z5094 u39 39) u86 86) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1383,Z6514,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R Z7726 u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩,⟨⟨Z507,(R (R Z5459 u86 86) u96 96),Z507,Z507⟩,⟨(R u29 Z1555 29),(R Z6832 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2521 113),Z3866⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5682 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1834,Z7093,Z1834,Z1834⟩,(R u120 (R u88 Z2879 88) 120),(R (R (R Z4339 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨Z35,Z4931,Z35,Z35⟩,⟨(R Z1117 u24 24),Z6146,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2171,Z7542,Z2171,Z2171⟩,Z3355⟩,⟨⟨Z282,(R (R Z5149 u39 39) u103 103),Z282,Z282⟩,⟨Z1412,(R Z6574 u108 108),Z1412,Z1412⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7770,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3671⟩,⟨⟨Z543,(R Z5525 u87 87),Z543,Z543⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6857,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2575,Z4050⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5731 u39 39) u96 96) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1866 u108 108),Z7205,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z2976 124),Z4447⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4983 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),Z6270,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z7578,Z2209,Z2209⟩,Z3451⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R (R Z5227 u39 39) u87 87) u103 103),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1470 29),(R Z6670 u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R (R Z7826 u108 108) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3726⟩,⟨⟨Z564,(R Z5567 u87 87),Z564,Z564⟩,⟨Z1760,Z6948,Z1760,Z1760⟩,(R u113 Z2614 113),Z4103⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5801,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1947,Z7316,Z1947,Z1947⟩,Z3038,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z6382,Z1348,Z1348⟩,⟨Z2247,(R Z7629 u128 128),Z2247,Z2247⟩,Z3536⟩,⟨⟨Z485,Z5292,Z485,Z485⟩,⟨(R u93 Z1494 93),Z6798,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3793⟩,⟨⟨(R u16 Z584 16),(R (R Z5627 u39 39) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1818,(R Z7017 u108 108),Z1818,Z1818⟩,Z2734,(R Z4211 u96 96)⟩,⟨⟨(R Z934 u86 86),Z5966,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2041,Z7493,Z2041,Z2041⟩,(R u109 (R u93 Z3151 93) 109),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1009 20),Z6062,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2136,Z7529,Z2136,Z2136⟩,Z3319⟩,⟨⟨(R u1 Z195 1),(R Z5110 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,Z6534,Z1391,Z1391⟩,⟨(R u109 Z2317 109),(R Z7734 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3632⟩,⟨⟨Z519,(R (R (R Z5481 u39 39) u86 86) u103 103),Z519,Z519⟩,⟨(R u29 Z1565 29),Z6839,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49),Z3875⟩,⟨⟨Z671,Z5697,Z671,Z671⟩,⟨Z1838,(R Z7138 u108 108),Z1838,Z1838⟩,(R u49 Z2895 49),(R Z4347 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4960 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),Z6178,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2181,(R Z7546 u108 108),Z2181,Z2181⟩,Z3375⟩,⟨⟨Z291,Z5164,Z291,Z291⟩,⟨Z1416,Z6586,Z1416,Z1416⟩,⟨(R u109 Z2356 109),(R Z7786 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3691⟩,⟨⟨Z547,(R (R Z5536 u87 87) u96 96),Z547,Z547⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6868 u108 108) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2579 49),Z4056⟩,⟨⟨Z776,(R Z5742 u96 96),Z776,Z776⟩,⟨(R Z1870 u108 108),Z7209,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2997 u126 126),(R (R Z4484 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,Z4997,Z87,Z87⟩,⟨Z1315,Z6349,Z1315,Z1315⟩,⟨Z2232,Z7583,Z2232,Z2232⟩,Z3472⟩,⟨⟨(R u1 Z408 1),Z5242,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z6684,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),(R Z7836 u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3733⟩,⟨⟨Z568,(R Z5580 u87 87),Z568,Z568⟩,⟨Z1765,(R Z6952 u108 108),Z1765,Z1765⟩,Z2628,Z4138⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5817 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1957,(R Z7355 u108 108),Z1957,Z1957⟩,(R u124 Z3080 124),(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5031 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z6414,Z1355,Z1355⟩,⟨Z2257,Z7692,Z2257,Z2257⟩,Z3564⟩,⟨⟨Z491,(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),Z491,Z491⟩,⟨(R u29 Z1502 29),Z6803,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2492 49),Z3817⟩,⟨⟨Z599,(R Z5657 u96 96),Z599,Z599⟩,⟨Z1822,(R Z7033 u128 128),Z1822,Z1822⟩,(R Z2757 u56 56),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z954,Z5990,Z954,Z954⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z7498,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,(R u62 (R Z3182 u61 61) 62),(R (R Z4623 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4913 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z6094,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2152,Z7534,Z2152,Z2152⟩,Z3326⟩,⟨⟨(R u65 Z232 65),(R (R Z5130 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1396,Z6546,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z7742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3639⟩,⟨⟨Z533,(R Z5489 u86 86),Z533,Z533⟩,⟨(R u93 Z1591 93),Z6843,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2551 113),Z3879⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1850,(R Z7151 u128 128),Z1850,Z1850⟩,(R u113 Z2934 113),(R (R Z4379 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4970 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z6210,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2185 u108 108),Z7552,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3385⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5171 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u20 Z1424 20),Z6614,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2362 109),(R (R Z7802 u108 108) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3710⟩,⟨⟨Z555,(R (R (R Z5551 u39 39) u87 87) u103 103),Z555,Z555⟩,⟨Z1733,Z6876,Z1733,Z1733⟩,(R u49 Z2590 49),(R Z4080 u96 96)⟩,⟨⟨(R u16 Z783 16),(R (R Z5762 u39 39) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1924,Z7307,Z1924,Z1924⟩,(R Z3023 u60 60),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5007 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,Z6362,Z1323,Z1323⟩,⟨(R Z2237 u108 108),(R Z7612 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3505⟩,⟨⟨(R u65 Z447 65),(R Z5262 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z6737,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2452,(R Z7848 u128 128),Z2452,Z2452⟩,Z3756⟩,⟨⟨Z573,(R (R (R Z5600 u39 39) u96 96) u103 103),Z573,Z573⟩,⟨Z1789,(R Z6958 u128 128),Z1789,Z1789⟩,(R u124 (R u120 Z2665 120) 124),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5827 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1969,(R Z7370 u108 108),Z1969,Z1969⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z4564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,Z6429,Z1360,Z1360⟩,⟨(R Z2267 u60 60),Z7700,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3572⟩,⟨⟨Z498,(R Z5438 u86 86),Z498,Z498⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6811 u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2508 113),Z3847⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5666,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1826,Z7084,Z1826,Z1826⟩,Z2787,Z4231⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6000,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u120 Z2070 120),Z7513,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3234 u61 61),(R (R Z4630 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4924,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z6130,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2159,(R Z7538 u128 128),Z2159,Z2159⟩,Z3337⟩,⟨⟨Z267,(R Z5139 u96 96),Z267,Z267⟩,⟨Z1408,Z6562,Z1408,Z1408⟩,⟨Z2329,(R (R Z7753 u108 108) u128 128),Z2329,Z2329⟩,Z3645⟩,⟨⟨Z538,(R (R (R Z5513 u39 39) u87 87) u103 103),Z538,Z538⟩,⟨(R u16 Z1625 16),Z6850,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2555 113),Z3883⟩,⟨⟨Z724,(R Z5724 u96 96),Z724,Z724⟩,⟨Z1857,(R Z7166 u128 128),Z1857,Z1857⟩,(R u62 Z2964 62),(R Z4403 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4974 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),Z6238,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2196,Z7557,Z2196,Z2196⟩,Z3417⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z5211 u86 86) u96 96),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u124 Z1443 124),Z6654,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2386 45),(R Z7816 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3716⟩,⟨⟨Z560,(R (R (R Z5560 u39 39) u87 87) u103 103),Z560,Z560⟩,⟨Z1749,(R Z6900 u128 128),Z1749,Z1749⟩,(R u113 Z2604 113),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u16 Z790 16),(R (R Z5789 u39 39) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1940,Z7312,Z1940,Z1940⟩,(R u124 Z3031 124),(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5016,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,Z6370,Z1330,Z1330⟩,⟨Z2241,Z7620,Z2241,Z2241⟩,Z3528⟩,⟨⟨Z475,Z5280,Z475,Z475⟩,⟨(R u93 Z1490 93),(R Z6772 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2456,Z3765⟩,⟨⟨(R u16 Z578 16),Z5612,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1813 u103 103),(R Z6994 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2714 113),Z4172⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5856,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1974,Z7390,Z1974,Z1974⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5065 u39 39) u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1374,Z6494,Z1374,Z1374⟩,⟨(R u45 Z2301 45),(R (R Z7717 u108 108) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3593⟩,⟨⟨Z502,(R Z5449 u86 86),Z502,Z502⟩,⟨(R u93 Z1532 93),(R Z6817 u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2513 113),Z3855⟩,⟨⟨Z618,Z5675,Z618,Z618⟩,⟨Z1830,(R Z7088 u108 108),Z1830,Z1830⟩,(R (R Z2839 u87 87) u103 103),(R Z4319 u86 86)⟩,⟨⟨(R u20 Z992 20),Z6010,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z7517,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R Z3260 u128 128),(R (R Z4648 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1003 20),Z6046,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z2116 109),Z7525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u72 Z180 72),(R Z5097 u86 86),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1384,Z6518,Z1384,Z1384⟩,⟨(R u109 Z2314 109),(R Z7731 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩,⟨⟨Z509,(R (R Z5463 u86 86) u96 96),Z509,Z509⟩,⟨(R u29 Z1556 29),Z6833,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2522,Z3868⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5687,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1835,(R Z7094 u128 128),Z1835,Z1835⟩,(R u120 (R u88 Z2882 88) 120),(R (R (R Z4340 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4932,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1118 u24 24),Z6150,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2172,Z7543,Z2172,Z2172⟩,Z3359⟩,⟨⟨(R u72 Z284 72),Z5152,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1413,Z6578,Z1413,Z1413⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7775 u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3675⟩,⟨⟨Z544,(R Z5527 u87 87),Z544,Z544⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6862 u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2576 49),Z4051⟩,⟨⟨(R Z772 u80 80),(R Z5732 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1867,Z7206,Z1867,Z1867⟩,(R u124 Z2986 124),Z4451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4993,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z6274,Z1304,Z1304⟩,⟨Z2210,Z7580,Z2210,Z2210⟩,Z3456⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5230 u87 87),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u29 Z1473 29),Z6677,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),(R (R Z7829 u108 108) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3727⟩,⟨⟨Z565,(R Z5571 u87 87),Z565,Z565⟩,⟨Z1761,Z6949,Z1761,Z1761⟩,(R u113 Z2615 113),Z4104⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5802,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1949,Z7321,Z1949,Z1949⟩,Z3043,(R Z4535 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,Z6386,Z1349,Z1349⟩,⟨Z2249,Z7688,Z2249,Z2249⟩,Z3538⟩,⟨⟨Z486,Z5293,Z486,Z486⟩,⟨(R u93 Z1499 93),(R Z6799 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3795⟩,⟨⟨Z585,(R (R Z5631 u39 39) u103 103),Z585,Z585⟩,⟨Z1819,(R (R Z7021 u108 108) u128 128),Z1819,Z1819⟩,(R u62 Z2743 62),(R Z4212 u96 96)⟩,⟨⟨Z936,Z5974,Z936,Z936⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z7494 u108 108),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u62 Z3169 62),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z6078,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z2138,Z7531,Z2138,Z2138⟩,Z3320⟩,⟨⟨(R u65 Z221 65),(R Z5114 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1392,Z6538,Z1392,Z1392⟩,⟨(R u109 Z2318 109),Z7735,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3633⟩,⟨⟨Z522,(R (R (R Z5482 u39 39) u86 86) u103 103),Z522,Z522⟩,⟨(R u29 Z1566 29),Z6840,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2527 49),Z3876⟩,⟨⟨(R u16 Z682 16),Z5701,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1845,Z7139,Z1845,Z1845⟩,(R u113 Z2921 113),(R Z4350 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4961 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z6182,Z1167,Z1167⟩,⟨Z2182,(R Z7547 u108 108),Z2182,Z2182⟩,Z3376⟩,⟨⟨(R Z298 u86 86),(R (R Z5165 u39 39) u103 103),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u20 Z1418 20),Z6606,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2357 109),Z7789,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3696⟩,⟨⟨Z548,(R (R Z5537 u87 87) u96 96),Z548,Z548⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6869,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2586 49),(R Z4063 u86 86)⟩,⟨⟨(R u16 Z778 16),(R Z5746 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u109 Z1905 109),(R Z7247 u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2999,Z4487⟩⟩,⟨⟨⟨Z88,(R Z5003 u96 96),Z88,Z88⟩,⟨Z1316,Z6350,Z1316,Z1316⟩,⟨Z2233,(R Z7587 u128 128),Z2233,Z2233⟩,Z3496⟩,⟨⟨(R u65 Z434 65),Z5253,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6705 u128 128),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2433 u103 103),Z7844,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3735⟩,⟨⟨Z569,Z5589,Z569,Z569⟩,⟨(R Z1786 u39 39),Z6953,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2649 u56 56) u60 60),(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5818 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z7362,Z1962,Z1962⟩,(R u124 Z3082 124),(R (R Z4557 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5035 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z6418,Z1356,Z1356⟩,⟨Z2260,(R Z7696 u128 128),Z2260,Z2260⟩,Z3566⟩,⟨⟨Z492,(R (R Z5426 u86 86) u87 87),Z492,Z492⟩,⟨(R u29 Z1503 29),(R Z6805 u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2505 49),Z3818⟩,⟨⟨Z605,(R Z5658 u96 96),Z605,Z605⟩,⟨Z1823,Z7039,Z1823,Z1823⟩,(R u120 Z2763 120),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z962,Z5994,Z962,Z962⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z7499,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u62 (R Z3183 u61 61) 62),(R (R Z4624 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4916,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1050 29),Z6102,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2156,Z7535,Z2156,Z2156⟩,Z3327⟩,⟨⟨(R u65 Z233 65),Z5132,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1402,Z6550,Z1402,Z1402⟩,⟨(R u109 Z2324 109),(R Z7747 u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3641⟩,⟨⟨Z534,(R Z5494 u86 86),Z534,Z534⟩,⟨(R u93 Z1592 93),(R Z6847 u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2552 113),Z3880⟩,⟨⟨(R Z719 u80 80),(R Z5718 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1851,(R Z7152 u108 108),Z1851,Z1851⟩,Z2942,(R (R (R Z4390 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4971 u39 39) u87 87) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,Z6214,Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z7554,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3386⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5173,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u20 Z1427 20),(R Z6630 u108 108),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2364 109),(R Z7807 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3712⟩,⟨⟨Z556,(R Z5554 u87 87),Z556,Z556⟩,⟨Z1734,(R Z6877 u128 128),Z1734,Z1734⟩,(R u49 Z2591 49),Z4083⟩,⟨⟨(R u16 Z784 16),(R (R Z5763 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1925,Z7309,Z1925,Z1925⟩,(R u124 Z3026 124),(R (R (R Z4522 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5013 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1327,Z6365,Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R Z7613 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3510⟩,⟨⟨Z455,(R Z5263 u96 96),Z455,Z455⟩,⟨(R u93 Z1487 93),Z6742,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u16 Z2453 16),Z3758⟩,⟨⟨Z574,(R Z5601 u96 96),Z574,Z574⟩,⟨(R Z1791 u39 39),Z6960,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u124 (R u120 Z2671 120) 124),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z5831 u39 39) u103 103),Z883,Z883⟩,⟨Z1971,Z7371,Z1971,Z1971⟩,(R (R u124 Z3100 124) u128 128),Z4568⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5058 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1363,Z6430,Z1363,Z1363⟩,⟨(R Z2268 u60 60),(R Z7704 u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3575⟩,⟨⟨Z499,(R (R Z5443 u86 86) u96 96),Z499,Z499⟩,⟨(R u29 Z1508 29),Z6812,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2509 113),Z3848⟩,⟨⟨(R Z615 u108 108),Z5667,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1827,Z7085,Z1827,Z1827⟩,(R (R Z2808 u39 39) u56 56),Z4232⟩,⟨⟨(R Z986 u84 84),(R Z6002 u108 108),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u72 Z2071 72),Z7514,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3256,(R (R Z4631 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4926 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z6134,Z1105,Z1105⟩,⟨Z2161,(R Z7539 u108 108),Z2161,Z2161⟩,Z3339⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5140 u39 39) u96 96) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1409,(R Z6565 u128 128),Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R Z7758 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3647⟩,⟨⟨Z539,(R Z5516 u87 87),Z539,Z539⟩,⟨(R Z1628 u24 24),Z6851,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2556 113),Z3884⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1860,Z7174,Z1860,Z1860⟩,(R u62 Z2965 62),(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4978 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),Z6250,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z7559,Z2197,Z2197⟩,Z3422⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u124 Z1449 124),Z6658,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2394 45),(R Z7818 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3718⟩,⟨⟨Z561,(R (R (R Z5561 u39 39) u87 87) u103 103),Z561,Z561⟩,⟨Z1753,Z6903,Z1753,Z1753⟩,(R u113 Z2605 113),Z4095⟩,⟨⟨(R u16 Z793 16),(R (R Z5791 u39 39) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1943,(R Z7313 u108 108),Z1943,Z1943⟩,(R u124 Z3032 124),(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5021 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1335,(R Z6374 u108 108),Z1335,Z1335⟩,⟨Z2243,(R Z7622 u128 128),Z2243,Z2243⟩,Z3530⟩,⟨⟨Z478,(R (R Z5285 u39 39) u103 103),Z478,Z478⟩,⟨(R u93 Z1491 93),Z6793,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2483 u80 80) u108 108),Z3767⟩,⟨⟨Z580,(R (R Z5617 u39 39) u103 103),Z580,Z580⟩,⟨(R Z1814 u103 103),(R Z7002 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2719 113),(R Z4195 u86 86)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5954,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1975,Z7490,Z1975,Z1975⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128),Z4595⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5068,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1380,(R Z6505 u108 108),Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z7718,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3594⟩,⟨⟨Z503,(R (R Z5455 u86 86) u96 96),Z503,Z503⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z6829,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,(R u113 Z2514 113),Z3856⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5679,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1831,Z7089,Z1831,Z1831⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4327 u86 86) u96 96)⟩,⟨⟨(R u20 Z993 20),Z6018,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z7521 u128 128),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R Z3261 u128 128),Z4649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19913 ok19913)
