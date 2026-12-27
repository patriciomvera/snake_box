import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s20095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112160655638556) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 1130494776941264932) (lf 101716168319113) (lf 101716168319113)) (lf 1810635) (lf 3350935)) (node (node (lf 9740061028098481635332) (lf 13690896460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1499191) (lf 936857584546742342) (lf 1499191) (lf 1499191)) (lf 7852564549) (lf 3441023)) (node (node (lf 936828446616682632) (lf 698134917183275016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074909) (lf 7674584203072756809742) (lf 4094074909) (lf 4094074909)) (lf 7449976913) (lf 1597536)) (node (node (lf 53330676293649) (lf 936833944174329870) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638077577) (lf 8707800059272789360708) (lf 15638077577) (lf 15638077577)) (lf 2056435) (lf 105562780467216))) (node (node (node (lf 1597587) (lf 9298023790048298139676) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 1130504672680280102) (lf 59926403915789) (lf 59926403915789)) (lf 8389369941) (lf 3457357)) (node (node (lf 24740957888523) (lf 92365419544616) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076626847213796245654) (lf 1062963871671484496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449927719) (lf 1144021517400522768)) (node (node (lf 810733704834072708) (lf 1062934733338279944) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575607) (lf 1153022669743390742) (lf 12953575607) (lf 12953575607)) (lf 13724904574675183108148) (lf 107214061027372)) (node (node (lf 810740302977712260) (lf 936833944576983060) (lf 810740302977712260) (lf 810740302977712260)) (lf 130306155323533) (lf 141304358953199) (lf 7527055287578597376016))) (node (node (node (lf 11074117765) (lf 704556) (lf 11074117765) (lf 11074117765)) (node (lf 532527) (lf 1130538757541249062) (lf 532527) (lf 532527)) (lf 2080991) (lf 3539291)) (node (node (lf 918820095354028164) (lf 918833285130780716) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106115288719529) (lf 1108013062084804712) (lf 106115288719529) (lf 106115288719529)) (lf 1908967) (lf 138549404860440)) (node (node (lf 31338296188951) (lf 1130494775330652172) (lf 31338296188951) (lf 31338296188951)) (node (lf 581699) (lf 140750776483872) (lf 581699) (lf 581699)) (lf 16577880247) (lf 918841538044854318)) (node (node (lf 127005875364007) (lf 882790749182656534) (lf 127005875364007) (lf 127005875364007)) (lf 12322920488879407054918) (lf 3482023) (lf 12885426200))) (node (node (node (lf 9597689991) (lf 12080300084) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 891820488761327684) (lf 31339638464533) (lf 31339638464533)) (lf 1925351) (lf 3482023)) (node (node (lf 44531361898509) (lf 9298077846437966217268) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564851) (lf 1153003977105915912) (lf 1564851) (lf 1564851)) (lf 130307833233612) (lf 1134996726765027356)) (node (node (lf 85837127663781805736280076) (lf 1130537656284774412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630405) (lf 7674737337554715590692) (lf 1630405) (lf 1630405)) (lf 2105589) (lf 702640708586242064)) (node (node (lf 3825541157) (lf 137999849668640) (lf 3825541157) (lf 3825541157)) (lf 46734814781461) (lf 3440925) (lf 138546786959384)))) (node (node (node (node (lf 1138821) (lf 138548935098396) (lf 1138821) (lf 1138821)) (node (lf 828755251310133384) (lf 1130512369127571492) (lf 828755251310133384) (lf 828755251310133384)) (lf 2056415) (lf 3547567)) (node (node (lf 9731907719) (lf 704596) (lf 9731907719) (lf 9731907719)) (node (lf 65424767508519) (lf 1062958374113345606) (lf 65424767508519) (lf 65424767508519)) (lf 15638241445) (lf 107212047581200)) (node (node (lf 12013707411) (lf 85221278220296) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 828743699054985236) (lf 8389107741) (lf 8389107741)) (lf 909393) (lf 92369915838504)) (node (node (lf 352291) (lf 1130533258372415502) (lf 352291) (lf 352291)) (node (lf 614411) (lf 8707908152260916215888) (lf 614411) (lf 614411)) (lf 14020088513050675216444) (lf 9664462864))) (node (node (node (lf 1409359877) (lf 11274649640) (lf 1409359877) (lf 1409359877)) (node (lf 3154436111) (lf 1130512369261789222) (lf 3154436111) (lf 3154436111)) (lf 8389369885) (lf 3457359)) (node (node (lf 42333143932933) (lf 810740298346299432) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737953558581) (lf 1098992668690514000) (lf 35737953558581) (lf 35737953558581)) (lf 16040927463) (lf 1597464)) (node (node (lf 1237015) (lf 1098963530357309448) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 936838887815544864) (lf 17114325175) (lf 17114325175)) (lf 16980549861) (lf 105564055535660)) (node (node (lf 1026919682161262724) (lf 1062934734143586324) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8707800064226900869260) (lf 141304359002305) (lf 9298023783451228373008))) (node (node (node (lf 13221798021) (lf 98967723868206) (lf 13221798021) (lf 13221798021)) (node (lf 532525) (lf 1130511270958104632) (lf 532525) (lf 532525)) (lf 1585320401457348640) (lf 3440993)) (node (node (lf 9961448974183116652550) (lf 1135006070465789996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953526453) (lf 1071986464089030764) (lf 12953526453) (lf 12953526453)) (lf 15906726059) (lf 878294296783290396)) (node (node (lf 31337759285257) (lf 1130511268005314572) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 1071986461069115424) (lf 1728707) (lf 1728707)) (lf 140204310421687) (lf 98966986031156)) (node (node (lf 8486322024707295297670) (lf 936833944711200790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 663629) (lf 3211529) (lf 786456))) (node (node (node (lf 10134610055) (lf 112162400469046) (lf 10134610055) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 1044942876092203076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1990891) (lf 3449251)) (node (node (lf 5435957263) (lf 918839882871832640) (lf 5435957263) (lf 5435957263)) (node (lf 1466539) (lf 8707601867903835865096) (lf 1466539) (lf 1466539)) (lf 1957999) (lf 13087604776)) (node (node (lf 990895282651873428) (lf 698139315632504846) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15638077639) (lf 8781587017975575740452) (lf 15638077639) (lf 15638077639)) (lf 2007225) (lf 79171279847440)) (node (node (lf 57728185999397) (lf 138001863180320) (lf 57728185999397) (lf 57728185999397)) (lf 12544308438262509879316) (lf 3178789) (lf 1135007169977434136)))) (node (node (node (node (lf 1138823) (lf 756690504942682140) (lf 1138823) (lf 1138823)) (node (lf 1044936279962452104) (lf 1130531060825522212) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 2056395) (lf 3293509)) (node (node (lf 11342520453) (lf 16912449622) (lf 11342520453) (lf 11342520453)) (node (lf 135802102669491) (lf 1098987171132375110) (lf 135802102669491) (lf 135802102669491)) (lf 16443547845) (lf 107212047745040)) (node (node (lf 46731190509587) (lf 828747552714588168) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685058205) (lf 1098959680723746836) (lf 12685058205) (lf 12685058205)) (lf 860241) (lf 878307491728326696)) (node (node (lf 1466531) (lf 738675560972320788) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 9076861061328427384936) (lf 59928551710733) (lf 59928551710733)) (lf 9445872513900345131196) (lf 6420223621556246741008))) (node (node (node (lf 4630618117) (lf 11274993704) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 1130531060959739942) (lf 855780147877691534) (lf 855780147877691534)) (lf 138553297830044) (lf 3359063)) (node (node (lf 86321394720907) (lf 918826689403387944) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638497305) (lf 140751448268880) (lf 31339638497305) (lf 31339638497305)) (lf 16577847527) (lf 98966985670680)) (node (node (lf 10134634630) (lf 698136016963354636) (lf 10134634630) (lf 10134634630)) (node (lf 11806208975238779568160) (lf 140748494503968) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1135041812513980596) (lf 10939531308)) (node (node (lf 88859811084653856798556166) (lf 1098963531162615828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6376005703) (lf 3162371) (lf 810733698323546136))) (node (node (node (lf 2617319431) (lf 11677630510) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 1130517868027969592) (lf 3691421747) (lf 3691421747)) (lf 843877) (lf 3162467)) (node (node (lf 79174434898054) (lf 105559559241772) (lf 79174434898054) (lf 79174434898054)) (node (lf 499739) (lf 1108015261108060268) (lf 499739) (lf 499739)) (lf 8389501005) (lf 878297595318222876)) (node (node (lf 237595) (lf 1130517865075179532) (lf 237595) (lf 237595)) (node (lf 11953940565910645915652) (lf 7674593222366639472676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023669) (lf 112161125564492)) (node (node (lf 22542605918217) (lf 1062934734277804054) (lf 22542605918217) (lf 22542605918217)) (lf 6510223437) (lf 3326217) (lf 918826688060915736))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 1071964473856475204) (lf 134702591025301) (lf 134702591025301)) (lf 1990819) (lf 3391869)) (node (node (lf 2214731789) (lf 137998641618964) (lf 2214731789) (lf 2214731789)) (node (lf 2056363) (lf 1062926485121400844) (lf 2056363) (lf 2056363)) (lf 8523735087) (lf 13087703092)) (node (node (lf 35736342732825) (lf 738675560569667598) (lf 35736342732825) (lf 35736342732825)) (node (lf 1712325) (lf 8781695104366632828964) (lf 1712325) (lf 1712325)) (lf 1908921) (lf 6641530507245635469328)) (node (node (lf 7046766601) (lf 127553751547936) (lf 7046766601) (lf 7046766601)) (lf 65426780905495) (lf 3326245) (lf 1144019866924613656)))) (node (node (node (node (lf 1204363) (lf 85767678689308) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 1107975678689460260) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 6510321741) (lf 3260743)) (node (node (lf 80396297311661228071944203) (lf 139654889193596) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 135801968320663) (lf 140750777180230) (lf 135801968320663) (lf 135801968320663)) (lf 7986815079) (lf 864780748316999696)) (node (node (lf 46732801155093) (lf 936833943771676680) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592303) (lf 7674584206371291693076) (lf 4362592303) (lf 4362592303)) (lf 16577880243) (lf 107213658685480)) (node (node (lf 88255274378863047984037892) (lf 882790749048438804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 59928551661581) (lf 2089087) (lf 819734300642869264))) (node (node (node (lf 10000343173) (lf 12214255660) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 1130534359494672422) (lf 4362461229) (lf 4362461229)) (lf 8523620447) (lf 3391835)) (node (node (lf 702640716170477700) (lf 1134999473396383784) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11511056563710483300376) (lf 1071984265065775208) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 16577781927) (lf 10939432984)) (node (node (lf 100065692762246) (lf 1130485979237498892) (lf 100065692762246) (lf 100065692762246)) (node (lf 140750441922748) (lf 140749836845088) (lf 140750441922748) (lf 140750441922748)) (lf 69826975031351) (lf 139648916504620)) (node (node (lf 127005338443943) (lf 747682760361295894) (lf 127005338443943) (lf 127005338443943)) (lf 5033746447) (lf 3318163) (lf 360472))) (node (node (node (lf 4764852231) (lf 139649654702126) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 1071957876786708536) (lf 16308953267) (lf 16308953267)) (lf 1892581) (lf 3260777)) (node (node (lf 95667109314694) (lf 1135019264605519916) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 140753461534830) (lf 1564861) (lf 1564861)) (lf 139104127639757) (lf 864780749122306076)) (node (node (lf 1286173) (lf 1130533258238197772) (lf 1286173) (lf 1286173)) (node (lf 5839052807) (lf 7674674287159932289060) (lf 5839052807) (lf 5839052807)) (lf 2023657) (lf 13087014996)) (node (node (lf 7046766631) (lf 1107970730551590934) (lf 7046766631) (lf 7046766631)) (lf 14027432081) (lf 3244301) (lf 1134999473395925016))) (node (node (node (lf 22541666230281) (lf 12885606464) (lf 22541666230281) (lf 22541666230281)) (node (lf 9002857885867424759956) (lf 1107993270875504708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7047258181) (lf 3539325)) (node (node (lf 79724190736521) (lf 129752774959212) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362575925) (lf 1153035863212032012) (lf 4362575925) (lf 4362575925)) (lf 131407344877742) (lf 13691805772)) (node (node (lf 53330676293661) (lf 1130504671069667342) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613961) (lf 8707691956389057855526) (lf 1613961) (lf 1613961)) (lf 1007731) (lf 9664036880)) (node (node (lf 128104447402149) (lf 130852286480416) (lf 128104447402149) (lf 128104447402149)) (lf 778323) (lf 3424565) (lf 95667980976156))))) (node (node (node (node (node (lf 90119) (lf 10469670940) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 828752501791981604) (lf 128105521160357) (lf 128105521160357)) (lf 2056413) (lf 3375425)) (node (node (lf 9740061028098951421958) (lf 13690912844) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 65424767508531) (lf 1130517868967493702) (lf 65424767508531) (lf 65424767508531)) (lf 7852564517) (lf 3506559)) (node (node (lf 114358941237384) (lf 698136016694919176) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389107765) (lf 8560027918612425900046) (lf 8389107765) (lf 8389107765)) (lf 909421) (lf 16912769148)) (node (node (lf 10625756967207516176400) (lf 1044920335231418382) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1908873) (lf 8781587035567761784900) (lf 1908873) (lf 1908873)) (lf 2056427) (lf 112159850332176))) (node (node (node (lf 7158066364012550996100) (lf 9298077833243826683932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 882796796832153638) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3490125)) (node (node (lf 42333143932939) (lf 1134999473395957800) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653869361651826838) (lf 1130533262801600592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7986798663) (lf 89620666875928)) (node (node (lf 85771907383428) (lf 1130533257969762312) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575599) (lf 1153051257046138902) (lf 12953575599) (lf 12953575599)) (lf 16980549875) (lf 98966985670700)) (node (node (lf 1026919682362613922) (lf 1130517865612050452) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 130305886822541) (lf 9445881521099734106302) (lf 783705505637187600))) (node (node (node (lf 13221601413) (lf 786476) (lf 13221601413) (lf 13221601413)) (node (lf 385041) (lf 140748629696550) (lf 385041) (lf 385041)) (lf 53332555735073) (lf 3318163)) (node (node (lf 918820095555379332) (lf 98961684070444) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953526455) (lf 1130538761970434152) (lf 12953526455) (lf 12953526455)) (lf 15638241449) (lf 138551552344088)) (node (node (lf 31337759301641) (lf 828747552983023628) (lf 31337759301641) (lf 31337759301641)) (node (lf 1614019) (lf 1071971067906097184) (lf 1614019) (lf 1614019)) (lf 17114783975) (lf 918841538447507508)) (node (node (lf 8486322024707362447522) (lf 1130511268676403222) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12322920488879407054862) (lf 3514795) (lf 13690830872))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 1130512371275055172) (lf 64325255864357) (lf 64325255864357)) (lf 1990887) (lf 3309941)) (node (node (lf 1140973577) (lf 7527136373262611120182) (lf 1140973577) (lf 1140973577)) (node (lf 1564843) (lf 936823494652723208) (lf 1564843) (lf 1564843)) (lf 138554371817676) (lf 1135014318951071772)) (node (node (lf 121506572181645) (lf 1107970729880502284) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995717) (lf 8560181053094384680996) (lf 15637995717) (lf 15637995717)) (lf 17248985273) (lf 9663873040)) (node (node (lf 2751766537) (lf 101165472088096) (lf 2751766537) (lf 2751766537)) (lf 64327135158293) (lf 3490077) (lf 864786790262095896)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468516) (lf 936838887815544859) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1826971) (lf 3178821)) (node (node (lf 11342520455) (lf 786516) (lf 11342520455) (lf 11342520455)) (node (lf 30239992635415) (lf 1130533262130511942) (lf 30239992635415) (lf 30239992635415)) (lf 16443613413) (lf 734172510832263184)) (node (node (lf 12013723795) (lf 738675560167014408) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 936830091722489876) (lf 12953559221) (lf 12953559221)) (lf 7315726417) (lf 107213658357800)) (node (node (lf 1351843) (lf 1071941932995690510) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 8781713142954398154832) (lf 15772262603) (lf 15772262603)) (lf 14020088513050138345532) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 95668786282536) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 936839992360697894) (lf 7449468967) (lf 7449468967)) (lf 16980353229) (lf 3539279)) (node (node (lf 42334217805837) (lf 7527091329569755938856) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772813337) (lf 1130537660848177232) (lf 31339772813337) (lf 31339772813337)) (lf 16577798375) (lf 92369915805720)) (node (node (lf 47832447000599) (lf 1107970729612066824) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 1044925280483049504) (lf 17114325167) (lf 17114325167)) (lf 16980549813) (lf 112161125400620)) (node (node (lf 1368103) (lf 1130533258775068692) (lf 1368103) (lf 1368103)) (lf 8707854109071898132620) (lf 17249067201) (lf 10469212184))) (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (node (lf 368657) (lf 891813891691561016) (lf 368657) (lf 368657)) (lf 12986944728738600452128) (lf 3490145)) (node (node (lf 96216999387275) (lf 864791188308672556) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622761) (lf 1130534364192292972) (lf 12416622761) (lf 12416622761)) (lf 9224444023324234301610) (lf 89620667007004)) (node (node (lf 31338296188937) (lf 891797947766325260) (lf 31338296188937) (lf 31338296188937)) (node (lf 1613893) (lf 1099008059235991584) (lf 1613893) (lf 1613893)) (lf 1144050111280365750) (lf 107214464090164)) (node (node (lf 1384489) (lf 1130517865746268182) (lf 1384489) (lf 1384489)) (lf 5436448785) (lf 3227913) (lf 16912449560))) (node (node (node (lf 11208351879) (lf 12214501430) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1130531062973005892) (lf 134702322573461) (lf 134702322573461)) (lf 1925315) (lf 3187075)) (node (node (lf 18143082815497) (lf 1135012667535818816) (lf 18143082815497) (lf 18143082815497)) (node (lf 1466523) (lf 8707610875103090622472) (lf 1466523) (lf 1466523)) (lf 1040495) (lf 1335340)) (node (node (lf 990895282651873420) (lf 1130484879860072462) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1908935) (lf 9002947946860493013028) (lf 1908935) (lf 1908935)) (lf 2105577) (lf 85771570872336)) (node (node (lf 57727112224777) (lf 108862053597216) (lf 57727112224777) (lf 57727112224777)) (lf 65426781003847) (lf 3195173) (lf 105558888153112)))) (node (node (node (node (lf 1204359) (lf 756690505747988508) (lf 1204359) (lf 1204359)) (node (lf 7181000715) (lf 1062939682415673380) (lf 7181000715) (lf 7181000715)) (lf 1663131) (lf 3342661)) (node (node (lf 11342585993) (lf 17046683734) (lf 11342585993) (lf 11342585993)) (node (lf 135802505339063) (lf 1130537660177088582) (lf 135802505339063) (lf 135802505339063)) (lf 16443547813) (lf 783715955024183312)) (node (node (lf 46732801122323) (lf 882790748243132424) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980091061) (lf 1107966880112705556) (lf 16980091061) (lf 16980091061)) (lf 7986913395) (lf 918826688060915747)) (node (node (lf 1351717) (lf 747682760227078164) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 9076870070726705397868) (lf 59928820162629) (lf 59928820162629)) (lf 9445872513900345000124) (lf 7527028265980833103888))) (node (node (node (lf 4630683653) (lf 11275075624) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1062940781927301158) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1826911) (lf 3424599)) (node (node (lf 112709673787525) (lf 9298077839840896450600) (lf 112709673787525) (lf 112709673787525)) (node (lf 11511056563710617616424) (lf 140754334384208) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 16040911047) (lf 107214463729688)) (node (node (lf 12215050386) (lf 1130481581190922252) (lf 12215050386) (lf 12215050386)) (node (lf 141300197728441) (lf 1044926379994693664) (lf 141300197728441) (lf 141300197728441)) (lf 2023543) (lf 13087014956)) (node (node (lf 88859811120682653817520134) (lf 1130537656821645332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7449747527) (lf 3187075) (lf 85768349646872))) (node (node (node (lf 4764803079) (lf 11677646894) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 1044936279022436408) (lf 12282405043) (lf 12282405043)) (lf 827427) (lf 3195235)) (node (node (lf 783705509597364358) (lf 1144019866924613676) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1007677) (lf 140754334613612) (lf 1007677) (lf 1007677)) (lf 8389500973) (lf 810737553593761820)) (node (node (lf 1286299) (lf 1044920335097200652) (lf 1286299) (lf 1286299)) (node (lf 13758931077) (lf 8560036937906308562980) (lf 13758931077) (lf 13758931077)) (lf 17249001705) (lf 112163273048140)) (node (node (lf 57727112241189) (lf 1071941933532561430) (lf 57727112241189) (lf 57727112241189)) (lf 53331750395921) (lf 3490059) (lf 92364614205464))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 1130534361507938372) (lf 134702322458773) (lf 134702322458773)) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 5435957261) (lf 16844587035) (lf 5435957261) (lf 5435957261)) (node (lf 2056347) (lf 1071933684510359564) (lf 2056347) (lf 2056347)) (lf 140203773485231) (lf 13087719478)) (node (node (lf 53328528777241) (lf 747682759824424974) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638077637) (lf 1153049058962374692) (lf 15638077637) (lf 15638077637)) (lf 2056315) (lf 7084252365015470014480)) (node (node (lf 57728185999369) (lf 138004279394336) (lf 57728185999369) (lf 57728185999369)) (lf 12618104422856248672278) (lf 3162407) (lf 112155823800344)))) (node (node (node (node (lf 1335435) (lf 1134992876326191132) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 140748495478820) (lf 3020201997) (lf 3020201997)) (lf 8389402717) (lf 3293511)) (node (node (lf 9597722763) (lf 810740295393443880) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 140754334302278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274567) (lf 918823943845543952)) (node (node (lf 46732801187861) (lf 1130517864806744072) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523358271) (lf 8560027921910960783380) (lf 8523358271) (lf 8523358271)) (lf 9224480056519836713138) (lf 92369916264488)) (node (node (lf 88255274414891845003001860) (lf 1130511268542185492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100344827939109294114947140) (lf 14093884496544902529118) (lf 864770297587662864))) (node (node (node (lf 11074084997) (lf 12885426220) (lf 11074084997) (lf 11074084997)) (node (lf 3154485265) (lf 1098969578946330662) (lf 3154485265) (lf 3154485265)) (lf 778327) (lf 3440987)) (node (node (lf 7526974222789667537028) (lf 810743593928343596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115288719541) (lf 1130534363923857512) (lf 106115288719541) (lf 106115288719541)) (lf 15503777959) (lf 13086916632)) (node (node (lf 18143619768341) (lf 85221546655756) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441922744) (lf 936856480001851424) (lf 140750441922744) (lf 140750441922744)) (lf 13798732086116386258998) (lf 139651063988268)) (node (node (lf 127005875314855) (lf 1130494776001740822) (lf 127005875314855) (lf 127005875314855)) (lf 7449862215) (lf 3350935) (lf 11677319192))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 1130534360702631992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925349) (lf 3309929)) (node (node (lf 1187857) (lf 138546787303468) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 1130538762775740532) (lf 1548467) (lf 1548467)) (lf 139104127590605) (lf 89620667334684)) (node (node (lf 18143888187405) (lf 1071941932861472780) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504384708614) (lf 8560118002699601379364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577798329) (lf 138551552344148)) (node (node (lf 31338833174537) (lf 1130538756467507222) (lf 31338833174537) (lf 31338833174537)) (lf 14027423888) (lf 3162383) (lf 98959536521240))) (node (node (node (lf 79790579942186610048679940) (lf 12885688384) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9002839869819446395028) (lf 1130538759554515012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7047258149) (lf 3359103)) (node (node (lf 114908697059469) (lf 130852286586990) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362575917) (lf 936826793187606542) (lf 4362575917) (lf 4362575917)) (lf 139654017663150) (lf 1597524)) (node (node (lf 35736342700049) (lf 882790748645785614) (lf 35736342700049) (lf 35736342700049)) (node (lf 15637979273) (lf 8560181054193896308774) (lf 15637979273) (lf 15637979273)) (lf 1007723) (lf 95667175669776)) (node (node (lf 101716168335497) (lf 138004682096672) (lf 101716168335497) (lf 101716168335497)) (lf 778315) (lf 3424567) (lf 98966515908636))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10469687324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 882795697320525860) (lf 128104447385737) (lf 128104447385737)) (lf 1810587) (lf 3506497)) (node (node (lf 9740061028098951421956) (lf 138552156323916) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 65425170178103) (lf 1044943975603830854) (lf 65425170178103) (lf 65425170178103)) (lf 6778560549) (lf 3539327)) (node (node (lf 114358941221000) (lf 698139315229851656) (lf 114358941221000) (lf 114358941221000)) (node (lf 4094009373) (lf 6124994653782087483412) (lf 4094009373) (lf 4094009373)) (lf 7449944145) (lf 16913031292)) (node (node (lf 303139) (lf 1130531059349127182) (lf 303139) (lf 303139)) (node (lf 1044949476048404616) (lf 1153035866970128452) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 2072701) (lf 9664364560))) (node (node (node (lf 1089541) (lf 1134992876326535196) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 1130511269750145062) (lf 3154468903) (lf 3154468903)) (lf 8389369933) (lf 3359055)) (node (node (lf 24740957921293) (lf 7527082322370501181480) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653868811560468630) (lf 1071971070926241872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986798631) (lf 107212852920344)) (node (node (lf 98966046916740) (lf 1071941932593037320) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341567) (lf 747687700647411744) (lf 17114341567) (lf 17114341567)) (lf 16443662517) (lf 107214463729708)) (node (node (lf 1026913085091496068) (lf 1044920335634071572) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8707854109071898132676) (lf 9445881521099733975230) (lf 7527091316375616405520))) (node (node (node (lf 11074183301) (lf 16912449580) (lf 11074183301) (lf 11074183301)) (node (lf 368681) (lf 140754334040102) (lf 368681) (lf 368681)) (lf 1585320401457348688) (lf 3375457)) (node (node (lf 1171471) (lf 98961818288172) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 140753058881640) (lf 12416639145) (lf 12416639145)) (lf 1908905) (lf 13087506460)) (node (node (lf 18143619751945) (lf 1130504670935449612) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 140751447654432) (lf 1630403) (lf 1630403)) (lf 17114783927) (lf 98966985932852)) (node (node (lf 8486285992611741450374) (lf 891797948437413910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1712209) (lf 3547567) (lf 688152))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 936856485035114564) (lf 64325255864341) (lf 64325255864341)) (lf 1892547) (lf 3252619)) (node (node (lf 44531361898505) (lf 918834385179476022) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564827) (lf 140746615422984) (lf 1564827) (lf 1564827)) (lf 1135037413930598604) (lf 1144021518205829148)) (node (node (lf 846763051944411276) (lf 140747891376140) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277897) (lf 8560226089090658467876) (lf 13356277897) (lf 13356277897)) (lf 2007273) (lf 810727101253746704)) (node (node (lf 7046766629) (lf 138001057775648) (lf 7046766629) (lf 7046766629)) (lf 64327135043605) (lf 3522845) (lf 1135002771930857496)))) (node (node (node (node (lf 1335429) (lf 756690502258327580) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 936838890701586468) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2056403) (lf 3195205)) (node (node (lf 92918464454789) (lf 16912449620) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424633159703) (lf 1071965573368102982) (lf 65424633159703) (lf 65424633159703)) (lf 15906676933) (lf 13087408144)) (node (node (lf 1220629) (lf 747682759421771784) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1044916484389994516) (lf 12953559197) (lf 12953559197)) (lf 893033) (lf 783718705078321192)) (node (node (lf 1368227) (lf 1130534357884059662) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 9003074071839315427408) (lf 1679437) (lf 1679437)) (lf 141304224719085) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (node (lf 7449468943) (lf 1130517866820010022) (lf 7449468943) (lf 7449468943)) (lf 14832738461) (lf 3391829)) (node (node (lf 80999653353768227677749252) (lf 918826688598081576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737953558553) (lf 1107999867945271376) (lf 35737953558553) (lf 35737953558553)) (lf 15638257863) (lf 10939105304)) (node (node (lf 47832446984211) (lf 140747891343368) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575905) (lf 1062939679260966944) (lf 4362575905) (lf 4362575905)) (lf 16443547829) (lf 112163272884268)) (node (node (lf 88858040197222780681601030) (lf 1071941933398343700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854107422429315212) (lf 17249050817) (lf 756690501989793816))) (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (node (lf 532521) (lf 1130512370469748792) (lf 532521) (lf 532521)) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 96216999387271) (lf 1135007169977434156) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953526441) (lf 1099008061853302892) (lf 12953526441) (lf 12953526441)) (lf 1941613) (lf 107212853051420)) (node (node (lf 10330428900450345598996) (lf 1130512367516958732) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953868503918561476612) (lf 140753326932000) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 17249001717) (lf 105564055797824)) (node (node (lf 2751782949) (lf 1044920335768289302) (lf 2751782949) (lf 2751782949)) (lf 794705) (lf 3260681) (lf 17046683672))) (node (node (node (lf 13355835527) (lf 12214517814) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 1062957274601717828) (lf 101716973625493) (lf 101716973625493)) (lf 1925283) (lf 3219847)) (node (node (lf 1140957193) (lf 9372081002112122585152) (lf 1140957193) (lf 1140957193)) (node (lf 2056371) (lf 8707691939896383438856) (lf 2056371) (lf 2056371)) (lf 8523735087) (lf 1597484)) (node (node (lf 8117414155484147122316) (lf 698140415144149006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630345) (lf 9076734923155465437220) (lf 1630345) (lf 1630345)) (lf 17248886969) (lf 6198808649475800924176)) (node (node (lf 3825541129) (lf 138001997414432) (lf 3825541129) (lf 3825541129)) (lf 47834326425623) (lf 3227941) (lf 105559559241752)))) (node (node (node (node (lf 1335431) (lf 810733698323677212) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 1071946881670430756) (lf 11745452171) (lf 11745452171)) (lf 9224371956932425629850) (lf 3162439)) (node (node (lf 756683911430455428) (lf 16912449632) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107859607) (lf 1107994370387132486) (lf 101717107859607) (lf 101717107859607)) (lf 15369543845) (lf 878297594512916496)) (node (node (lf 29139004497941) (lf 891797947497889800) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091037) (lf 140747420729364) (lf 16980091037) (lf 16980091037)) (lf 16577896691) (lf 918841537642201128)) (node (node (lf 29140078370853) (lf 1130494775867523092) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 1153056760375722092) (lf 44535388872717) (lf 44535388872717)) (lf 9445872513899808129212) (lf 783705503087034384))) (node (node (node (lf 4630814725) (lf 11677319212) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 1130533259983028262) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6510338135) (lf 3490135)) (node (node (lf 112710479126669) (lf 9371864816135868874792) (lf 112710479126669) (lf 112710479126669)) (node (lf 11511025036863824265240) (lf 1062977065811017832) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16040911015) (lf 107215269134360)) (node (node (lf 100065692762246) (lf 698139315498287116) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115624304824) (lf 1062940778772611104) (lf 106115624304824) (lf 106115624304824)) (lf 69826975260727) (lf 138549404860460)) (node (node (lf 100617059377319) (lf 140754333892628) (lf 100617059377319) (lf 100617059377319)) (lf 5436399631) (lf 3195139) (lf 1134992876326060056))) (node (node (node (lf 1543626759) (lf 11677728814) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 1130531062167699512) (lf 12148170899) (lf 12148170899)) (lf 942183) (lf 3178857)) (node (node (lf 95667176464522) (lf 112155823800364) (lf 95667176464522) (lf 95667176464522)) (node (lf 516123) (lf 1099009161364930670) (lf 516123) (lf 516123)) (lf 7315497005) (lf 878300893853155356)) (node (node (lf 1269907) (lf 1130531059214909452) (lf 1269907) (lf 1269907)) (node (lf 1026932878448541828) (lf 8707610890496253411364) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2105591) (lf 1135019269370642508)) (node (node (lf 3825541159) (lf 1130534358420930582) (lf 3825541159) (lf 3825541159)) (lf 5436448785) (lf 3522827) (lf 92364748423192))) (node (node (node (lf 7305658333200028598407) (lf 112163071557696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 1098986071620747332) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315726437) (lf 3441021)) (node (node (lf 2214731785) (lf 90170356359204) (lf 2214731785) (lf 2214731785)) (node (lf 9224227824150015983770) (lf 140746883858444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 140203773452463) (lf 12886237248)) (node (node (lf 35736342732817) (lf 1130494775464869902) (lf 35736342732817) (lf 35736342732817)) (node (lf 14027366537) (lf 1153051257985663012) (lf 14027366537) (lf 14027366537)) (lf 1024123) (lf 702640713149677584)) (node (node (lf 101716168335525) (lf 129752774836256) (lf 101716168335525) (lf 101716168335525)) (lf 778333) (lf 3211559) (lf 92369446043676)))) (node (node (node (node (lf 1597579) (lf 9297969746852769595420) (lf 1597579) (lf 1597579)) (node (lf 7315234853) (lf 140754334023716) (lf 7315234853) (lf 7315234853)) (lf 6510321693) (lf 3375437)) (node (node (lf 11476770955) (lf 918826688060948520) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1044949473161969744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047274535) (lf 107212048072720)) (node (node (lf 99516339626131) (lf 1044920334828765192) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341879) (lf 140747554947094) (lf 8523341879) (lf 8523341879)) (lf 2007157) (lf 1134999476013858856)) (node (node (lf 99517145063557) (lf 891797948303196180) (lf 99517145063557) (lf 99517145063557)) (lf 100344827939109294114947084) (lf 14093884496544902398014) (lf 918813493921415184))) (node (node (node (lf 13221568645) (lf 13690830892) (lf 13221568645) (lf 13221568645)) (node (lf 385069) (lf 1130537658029604902) (lf 385069) (lf 385069)) (lf 8523604055) (lf 3473755)) (node (node (lf 918813498284261508) (lf 819750793317302316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107974313) (lf 1099005862830047336) (lf 101717107974313) (lf 101717107974313)) (lf 1908841) (lf 10939531288)) (node (node (lf 13745439023113) (lf 738675560435449868) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441906360) (lf 140750642249760) (lf 140750441906360) (lf 140750441906360)) (lf 13798732086115580952630) (lf 810743601377476654)) (node (node (lf 127004935774343) (lf 828747553654112278) (lf 127004935774343) (lf 127004935774343)) (lf 6375923727) (lf 3416479) (lf 12080021528))) (node (node (node (lf 4764917767) (lf 105565196386356) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 1130537659237564472) (lf 1482805) (lf 1482805)) (lf 1876163) (lf 3342697)) (node (node (lf 9346855575561) (lf 819750795464851502) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548443) (lf 140753864188020) (lf 1548443) (lf 1548443)) (lf 1135037413930598604) (lf 107212853379100)) (node (node (lf 85837127537679366701088780) (lf 1130534357749841932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 126457193447558) (lf 8707691955289546227748) (lf 126457193447558) (lf 126457193447558)) (lf 2023609) (lf 13087014998)) (node (node (lf 57728185999399) (lf 90170355646496) (lf 57728185999399) (lf 57728185999399)) (lf 5839167571) (lf 3424537) (lf 105557411594264))) (node (node (node (lf 9739988966106397196292) (lf 138551351017536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002857884217955877012) (lf 140750642962500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315693637) (lf 3383707)) (node (node (lf 114908697059465) (lf 138005084799003) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362575901) (lf 1062927584633028622) (lf 4362575901) (lf 4362575901)) (lf 139654017630382) (lf 1597526)) (node (node (lf 53328528744465) (lf 1130511268139532302) (lf 53328528744465) (lf 53328528744465)) (node (lf 1908945) (lf 8707800052675719594040) (lf 1908945) (lf 1908945)) (lf 2072827) (lf 98965710602256)) (node (node (lf 128105521160359) (lf 17181138976) (lf 128105521160359) (lf 128105521160359)) (lf 104576584825608356753915930) (lf 3277113) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 10469769244) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 891802896575283236) (lf 128105521160329) (lf 128105521160329)) (lf 1827027) (lf 3522881)) (node (node (lf 92918464454791) (lf 139651667968076) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339772698647) (lf 1130531063107223622) (lf 31339772698647) (lf 31339772698647)) (lf 15906709733) (lf 89619861536784)) (node (node (lf 10134659219) (lf 698140414741495816) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 738671705165398036) (lf 8389107757) (lf 8389107757)) (lf 909417) (lf 17047249022)) (node (node (lf 319523) (lf 1062934733740933134) (lf 319523) (lf 319523)) (node (lf 630859) (lf 8707800060372300988486) (lf 630859) (lf 630859)) (lf 14020088513050675347548) (lf 9664380944))) (node (node (node (lf 872488965) (lf 9372080982320913285148) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 891803996086911014) (lf 4228243495) (lf 4228243495)) (lf 6241755165) (lf 3408207)) (node (node (lf 42333143965709) (lf 810740297540993064) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 1130534362313244752) (lf 1515577) (lf 1515577)) (lf 6912794663) (lf 1335320)) (node (node (lf 810733704834072708) (lf 1130534357481406472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819292335) (lf 828752495148040224) (lf 12819292335) (lf 12819292335)) (lf 139104664576181) (lf 100066497314860)) (node (node (lf 8412526037914533249156) (lf 1130531059751780372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8117504253868195217548) (lf 17249067261) (lf 864770299735310352))) (node (node (node (lf 13221666949) (lf 17046683692) (lf 13221666949) (lf 13221666949)) (node (lf 4362444817) (lf 882806692436803640) (lf 4362444817) (lf 4362444817)) (lf 12986944728738600452128) (lf 3408225)) (node (node (lf 3154255887) (lf 98962489376812) (lf 3154255887) (lf 3154255887)) (node (lf 106115288703145) (lf 140754334580840) (lf 106115288703145) (lf 106115288703145)) (lf 16040960235) (lf 756694358065217564)) (node (node (lf 31338296188949) (lf 882790748511567884) (lf 31338296188949) (lf 31338296188949)) (node (lf 1663171) (lf 140753058463776) (lf 1663171) (lf 1663171)) (lf 16577781943) (lf 107214463991860)) (node (node (lf 8486322021408760414342) (lf 1130512368188047382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6510223437) (lf 3178761) (lf 704536))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 1130517868833275972) (lf 64324987297813) (lf 64324987297813)) (lf 1892515) (lf 3277175)) (node (node (lf 2214731791) (lf 918839882737614912) (lf 2214731791) (lf 2214731791)) (node (lf 2056383) (lf 7674584199774221926408) (lf 2056383) (lf 2056383)) (lf 138554371768524) (lf 11275624488)) (node (node (lf 990878240020267148) (lf 140754333827084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712327) (lf 8707800041680603316260) (lf 1712327) (lf 1712327)) (lf 16443580601) (lf 864770297587499024)) (node (node (lf 31338833158153) (lf 107762541953056) (lf 31338833158153) (lf 31338833158153)) (lf 12544200348022960848916) (lf 3244321) (lf 864791188308672536)))) (node (node (node (node (lf 1597573) (lf 7527028272577902870556) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 1044925283906158628) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1728667) (lf 3227973)) (node (node (lf 9731907717) (lf 17046683732) (lf 9731907717) (lf 9731907717)) (node (lf 93696104730989123407855638) (lf 1130534361642156102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676901) (lf 89619861700624)) (node (node (lf 15944596496403) (lf 1130494775062216712) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980123837) (lf 1062930883167911956) (lf 16980123837) (lf 16980123837)) (lf 893009) (lf 810740302842593320)) (node (node (lf 1400995) (lf 1130538755930636302) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1153051260938453072) (lf 42336231399437) (lf 42336231399437)) (lf 9445872513900345131228) (lf 756683905188560912))) (node (node (node (lf 2483134469) (lf 112161460944936) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 1044926383417786406) (lf 131403384938639) (lf 131403384938639)) (lf 16980353181) (lf 3424597)) (node (node (lf 81000834017446539126980612) (lf 918826688732299304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953542169) (lf 1130538760359821392) (lf 35737953542169) (lf 35737953542169)) (lf 15638257831) (lf 13086588952)) (node (node (lf 100065692762246) (lf 140754333794312) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362543137) (lf 1071946878649925664) (lf 4362543137) (lf 4362543137)) (lf 139104664461493) (lf 13086916652)) (node (node (lf 88859811120685952419553314) (lf 1130534358286712852) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 8707854109071898083468) (lf 141304291885248) (lf 85764859985944))) (node (node (node (lf 1543577607) (lf 112161863598126) (lf 1543577607) (lf 1543577607)) (node (lf 532497) (lf 936849887965347896) (lf 532497) (lf 532497)) (lf 1585320401323032608) (lf 3539297)) (node (node (lf 783705509597364358) (lf 105558753935404) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 516157) (lf 1130537662727225452) (lf 516157) (lf 516157)) (lf 8389501035) (lf 783715955829489692)) (node (node (lf 1269787) (lf 936833944040112140) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 6789149506826970382372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16577896681) (lf 112163272949836)) (node (node (lf 31338833174565) (lf 1130531059885998102) (lf 31338833174565) (lf 31338833174565)) (lf 6510223377) (lf 3293449) (lf 864783491727163416))) (node (node (node (lf 11208417415) (lf 12214599734) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 1130533261996294212) (lf 134702591025317) (lf 134702591025317)) (lf 1990851) (lf 3375485)) (node (node (lf 44531361882121) (lf 85221547401228) (lf 44531361882121) (lf 44531361882121)) (node (lf 1400987) (lf 666609712812425228) (lf 1400987) (lf 1400987)) (lf 909359) (lf 11678277678)) (node (node (lf 18143888220177) (lf 85221680873486) (lf 18143888220177) (lf 18143888220177)) (node (lf 15637995657) (lf 1153035864822644772) (lf 15637995657) (lf 15637995657)) (lf 2105529) (lf 702640709660016656)) (node (node (lf 7046897705) (lf 114359611818016) (lf 7046897705) (lf 7046897705)) (lf 65427317907527) (lf 3309861) (lf 1135012667535654936)))) (node (node (node (node (lf 1597575) (lf 918820090991181852) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 1098968479434702884) (lf 15772016811) (lf 15772016811)) (lf 6510321749) (lf 3211591)) (node (node (lf 1006739467) (lf 17046683744) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 1130538759688732742) (lf 135802102669479) (lf 135802102669479)) (lf 1892455) (lf 810737552788455440)) (node (node (lf 46731190542357) (lf 1130512367248523272) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592311) (lf 6125057704176870785044) (lf 4362592311) (lf 4362592311)) (lf 16443662515) (lf 92369916166184)) (node (node (lf 88253503491431971867082756) (lf 828747553519894548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 59928820162573) (lf 9335178535360133824700) (lf 810727101253910544))) (node (node (node (lf 9463472261) (lf 12080021548) (lf 9463472261) (lf 9463472261)) (node (lf 3154485289) (lf 1071947981182058534) (lf 3154485289) (lf 3154485289)) (lf 794719) (lf 3359067)) (node (node (lf 112710479093893) (lf 1134999473396285480) (lf 112710479093893) (lf 112710479093893)) (node (lf 11511056563710617518104) (lf 1130533264412213352) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 16577781959) (lf 112163272884248)) (node (node (lf 12215050374) (lf 698140415009931276) (lf 12215050374) (lf 12215050374)) (node (lf 1153027620231151800) (lf 1062950674377408544) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 65428660084791) (lf 138551552344108)) (node (node (lf 96218610196615) (lf 738675561106538518) (lf 96218610196615) (lf 96218610196615)) (lf 7449747471) (lf 3219847) (lf 11274616856))) (node (node (node (lf 2617368583) (lf 138550143057966) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 1062950677531951160) (lf 12282388627) (lf 12282388627)) (lf 106994141370981130044981282) (lf 3211625)) (node (node (lf 95667176464518) (lf 112155958018092) (lf 95667176464518) (lf 95667176464518)) (node (lf 94905178124558540946620442) (lf 1108016360619688046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 68726792233005) (lf 878301993364799516)) (node (node (lf 1269899) (lf 1062934733606715404) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 1153012775078117412) (lf 1630279) (lf 1630279)) (lf 17249001657) (lf 1144026468625399884)) (node (node (lf 2751782921) (lf 1098963531296833558) (lf 2751782921) (lf 2751782921)) (lf 6510223377) (lf 3195149) (lf 92365419511832))) (node (node (node (lf 1122313) (lf 12885590080) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 1130537660042870852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852597349) (lf 3506557)) (node (node (lf 5435957257) (lf 114359612170320) (lf 5435957257) (lf 5435957257)) (node (lf 1548349) (lf 8781587004781436207116) (lf 1548349) (lf 1548349)) (lf 139654017663206) (lf 13087801408)) (node (node (lf 53328528777233) (lf 828747553117241358) (lf 53328528777233) (lf 53328528777233)) (node (lf 1908933) (lf 8560118003799113007142) (lf 1908933) (lf 1908933)) (lf 1040507) (lf 92368640737296)) (node (node (lf 92919941079177) (lf 138004547862560) (lf 92919941079177) (lf 92919941079177)) (lf 761939) (lf 3309863) (lf 10469343260)))) (node (node (node (node (lf 1335443) (lf 864776896805077020) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 828753601303609382) (lf 7315234829) (lf 7315234829)) (lf 6241820749) (lf 3391821)) (node (node (lf 1155085) (lf 92364748455976) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 1130531063778312272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449927751) (lf 107212048171024)) (node (node (lf 99516339626117) (lf 1130531058946473992) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341871) (lf 7674584207470803320854) (lf 8523341871) (lf 8523341871)) (lf 68727329169461) (lf 95668450738220)) (node (node (lf 125906229469349) (lf 1130512368053829652) (lf 125906229469349) (lf 125906229469349)) (lf 130306155323589) (lf 14093884496544365527102) (lf 7084333429808762830864))) (node (node (node (lf 10000375941) (lf 688172) (lf 10000375941) (lf 10000375941)) (node (lf 4362461201) (lf 1107976778201088038) (lf 4362461201) (lf 4362461201)) (lf 1040479) (lf 3490139)) (node (node (lf 918820095555379338) (lf 1135002771930857516) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639157) (lf 1130537662458789992) (lf 12416639157) (lf 12416639157)) (lf 1621353597059760168) (lf 13087014936)) (node (node (lf 18143619768329) (lf 747682759690207244) (lf 18143619768329) (lf 18143619768329)) (node (lf 565315) (lf 936857579513495584) (lf 565315) (lf 565315)) (lf 17114783987) (lf 918829992434565166)) (node (node (lf 100617059360903) (lf 1130504671606538262) (lf 100617059360903) (lf 100617059360903)) (lf 7449665551) (lf 3449251) (lf 12214255640))) (node (node (node (lf 4765048839) (lf 112162266251316) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286613) (lf 1130538758749208632) (lf 33538930286613) (lf 33538930286613)) (lf 1876131) (lf 3285391)) (node (node (lf 1140973581) (lf 7527091336166825705524) (lf 1140973581) (lf 1140973581)) (node (lf 2056381) (lf 140754334679156) (lf 2056381) (lf 2056381)) (lf 138554371817700) (lf 89620667432988)) (node (node (lf 85837127663781805736280084) (lf 1098963530625744908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027382981) (lf 7674728330355460833316) (lf 14027382981) (lf 14027382981)) (lf 17248985321) (lf 1144052856904466556)) (node (node (lf 57727112241161) (lf 91269867290656) (lf 57727112241161) (lf 57727112241161)) (lf 64327135158341) (lf 3391773) (lf 112155286667288))) (node (node (node (lf 9740061023700435124228) (lf 139650862661696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9002857885867424645268) (lf 140754334285892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315693605) (lf 3408255)) (node (node (lf 79724123619464) (lf 135250333098102) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389140541) (lf 140747018076174) (lf 8389140541) (lf 8389140541)) (lf 1144045712696983726) (lf 1335392)) (node (node (lf 53330676293657) (lf 891797947900542990) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712265) (lf 1153051259327840312) (lf 1712265) (lf 1712265)) (lf 2089211) (lf 100065222246416)) (node (node (lf 128104447402121) (lf 747687708499165220) (lf 128104447402121) (lf 128104447402121)) (lf 1827037) (lf 3506491) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p20095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d9423c8c3c84bf2d940f781070cb2197c2fe813505022f8a089cc110225084e21c8bd483132f8425f41139632302c5af8b5916c2044c5948c0b16be2d645b281ef065e1f3c16c856104f5044e0198b6508f2126c1a08a0d1416072c5738b6d097e195c32a86590cda19ac32f86530c1a16d430a85fd069e0d441ad841f070e0f841f783fd0c7e19342ff8c1f056e0ae414182850a6e097c08982d703120014109845695cf072c5734c0b86f20d825f8c55505b12b9e0198b6508f2126c1a084bf0cae19b4306835107ca2b9a14bc18d052d18b6339862c977f0cfc1a84b6f830e06ca5b5c187093a30c25b3c0dd00fd2b9e2a88b6a8cbb08bc5b445cf96ce2db21b0cc1106c114560c3851486c32d645738c1d0b9e0d145738361009601445df8b5086c30d845af802d16ca07c4040865d16da15545b74b698a0e2da232ec5d10c0219745b281f118151f4e24e8c1a8b9f2b9c5b281f116c2014c3e9856916d6312432d86430b9e2fc402983410aba2db45b281f10ad22dac62486550cd618542518b1f0936196c32185cf0be6041c6168b5f008e049415f8c45026a2d440348c1b16011f4e5738b6116b21f4c5b281f100520524604847716d615845b747d395ce2d6460e87d2988f03b403f47d395ce311c5b281f1097a1f541c287d308761f5c1a583dd082e0f9c31686731897191c2224c4988ee300a14bc4b9052d2d9e25c8b650a1a141c5b38b6f16d2168626385a0988f2d9425e8c11042131165b281f10682014c2518b1f00de04d40838bf1963200a45f88080985b00b45b281f10cb6190c2e78c2d00fd310e5d88c0298172d9424c8c0a9883163426e452189020f9429045db8cd6176a61fc01901b130d602f8c34987b0de45af4c1b830e075c60d48a7890e020a13dcb1916b22dac13d826507ca229a61dc287184530e658c8c37828e2ca261acc2318670a0409a4c31850e06ca042c1870109119e2328467004530be11180d2982b0d0414684a31846305430d4c2d81ea2ca2615c4c709ee30a629f84728c2306340e345b98b721842613c53b00f92fc60a28b28810b12945f84083898e1382000c0830002021214bc297038d309619f802d06a1308626384f897c7307c15b453d842e0bd229dcbe30c19115629e84550a752d966108b649847061c25381b297a312bc5e84c218ad62dba60fc32f16512fa60c38143050e2fa40414c1d82962ca260dc2290361306611180d8982f196c25f4c158c8617da609cc1116b111d623a84be88d312c42a5846909fd30462b78b6e8a2b08ac0d844918a2a12442394c0f82822ca2606c28d04fd302e1b084bf08f22d7a251c4a307e20d6a604cc0300a6196c170c0810547190c2e742a185420b84151427f830e09fa603c00b000e04ba13fc49d00b606ca13dc27f05b609ea09bc40307fe0ca42d24133826e004c0994bcd8a8a2f32602c18b00820682273c1070241138e273845b09c5300e24d84be852712540d4429185260a4417a4c01864e0a6a5ffc47100452ff6083813097f715fc06b4199830a00bc110819897f3041c0924bf7813602f23d9c2cd05b117ee3d98bf6851f0a3c34086690bf52fde3e4816f82de201a0bdc17b17ee06043e04bf78f9205ee0be817b10f505ae0a9816a82eb1ecc0ba4bf582ae054c05d4bf3813603422d0c5a109ed2e5e5cb812097e30a240d94bef86460cd25f6c25305e92fae0c684b508e52dee028805316f52fa60d98be789f6171a5f2c07f0bd717ac5f1c66d0b912f8627d865497bf01fc338c6150cd6171a317c6690c5d16f633885bd0c8e11222c3c41b0b0d2cce19f834e965719ac30a4b25964a2ccc0e68b2a964b07940ec8b2497bb101420983a697b706140cc4bd9846213e22c3c5750b0d2f5e0db84f8903f0cfc23c834e8187041c09140bf817e002406144d7860e135c2c547ed8c96193430247b382fa05dc3d54175903e1ecc0ba87ec903f05bc0bd881e8b2b10ac2ca433d8afa164c2ca8515091611ca19dc18b0076124c1378201034d0b6619e82d9067516de00285b70b690d76038835c880f15fc29f85a5080e146a5eac44b0b3e2f4e33d86448bbb19a42ee435d868a12dc1ae4bd1831a0a540fe81c6979f11ec0cc4bcd8652168a5e5c25305392f2632f85fc8cc70d0c0c58049004516e62dc8662931b26344c58414978f17c432b4bc58c8618422f8c66d0bd516ee2dd85f0839306340e44bc3820e04ba5e0c34506b918d631a844a977f12ec1ae4bb582a62ed25dec30d0671183e30785d98cca17625ddc30f0671189633e8624977315f42ca4bb78cda1832318c67d0c6118a62ef86468b83170431446359732191a319c64d0c6916fe2df8632975b054c5d64bb5885a0c340b54bb38c22190c2f74bad885e2eb22d1c57f0b452ec6306866d0cad2ebe0ab80d0975b0c540b54bab896213da5d4c45908b613da5d3c5c30ced2e6e1828b9a974b19ec337459b8aee10fc275859a9747063c0c882f48c0f15d430345df8ce6177a5d0c347069210525cfc3dd07d12e761ee83f2973710a4269858a8ca30544214815e8c0f10a42c444fd8bd213ee33585f281af13ec23084fc81ab035400880d68b8b171430345b38b66194422b4b998ce619c233dc67d0cf52e5e16385e386160cd22e1c5c30bc5113e1e6844d886e112a0b4c15302d10fd622783f50899) (ReplayFast.packedGroup 6 0x30b6616867498a30c942d48336982b043460a4519884a162a16bc51905ad313e1648336989b15141a74c45873a0fec2224c3f8ba619bc33d8c3d863a305a61dc5ab05b12ed605a8bb498730c3c61bc5ad17a130d618a8bb89867109426b4c31879a1112617c3870739308e2c58c230cdd30b631783e8984719ec60b41bf837e300260bc43f182d18ce1e384448b130c0c28f858887e718cc1f94c1f8b5a0b625e0c67b182d0e6e5e0839a983b0e1c1cd4c1b8cf6167a60bc4eb0b3d305628e8278982719dc2e7844498230c942d58338981f0c84605c2c306692fa61908be585860cda5f1c30f17a113c6278859e97c304540af4bd58a560aca5e8c32306712f3e29c859c8c6718cc3414bc18b6a19da2f1c3210576178a5cdc045034118ae0da82308bd712240d14443890a00ba1fec03b03490e2602680e300f5058e0a4866d0bd60002093c03f024e054c0b1841486c3129c0d8432d805e03b45f242d78212096a0c1c06b039102661c4809906c218ac1fe82d70786110c1968182972b01a461f81389727124c022827303512e4601580ed17ca2d3a5b8c22f01b12db6151865b18052dae08287928c7b0f9431e4b69805a30222e0cbb700a2061c01684790b6e2efc59983890997107c1e185c10995181e035860696cf127425f4b65812e03225b1c5c709f617ca5b0c261032d28260228a0896bf040c05f45178a2e096a5adc495009206925acc06f052a18425a9c045092609cc0d34b5181fe0f6a5a7c47b005d0ba624a804905d12ca60168080963f01cc5e04b19941a2c0e013804d16cd2c06083826d0249197e32f8b910a0e2e4a573c38d166528361518c16941711e42cbcbbf1666107c1ee839d0b2e132a28ac483005d128625085149413080c24487d584da069a3e9c4a10bcd188613186208f9f121459946218906066a1c5c4850c410b8e1c582e28cfb094c14f467380fe2f9c0d846718ce201f2017c02f04362f6a336c03304c2066a335c05b050e2dba28dc62f0a3519a601a819b0be2195c60145bb8c2616ec0cd466789120692332c3950f05198601d81a08cbf15ac5ca4401862210b40b443af893a077c0d843a9875210041d7465d89f6194c1ac80191865194e253805f09f630bc0d8464d88f2310c30a41c9845e12d40e44607845e181a1e5c657176e0f2c40f44c98a4611ca04ec4c90139086610b8472813b027410c460d8a2200222ebc1d50bad17fe2ff800907061832325c4a91841183e23e80970062087c057860f166517fe00483b500120e0c1b685fe8c8711e425f4641898e124231fc477097d185601886148c7b12045df463b845206c231cc56b05b118263048b5b03b22d3a31bc4511665188e5038a09082918861ca8b328c3f015c114849d0361186e288850916e118561ca881e8c1b1444581460983de07545a94607896a0712300c479180517fe2888b628bfb107422445f983b62fa22f9c04d0fa5179e0288c1a89230d0c24845e580be3052251c3410945175e02f8c3a8bab06145e7416f82fa05ba26bc57509ad057e0a8815e832f06140cb419b830a066a0b0c15102c105760a8815c869b0cfc1a641ad830e06b21adc34106b506c60c381b0835f061c0d7459d8aee16722e9c575173516262ba85888b1715d42c5459f8aee167a04cc6090131174630485e486c319341b045cf8c9a192a2dac64d0c4516c630085d08b4b190c30d45978cc218822cac6690bf10fbe33983ee8b2719cc30f44578cfa115a2c8c65f0ccd163e33285e68a6f19b42eb40058cd600121fec64107f9146e31d83fc899718f41fe44578c6e0ff21f7c63907f90b5e2ff82d68133175404c43618ba60262002c5b100090d6602f8c228527062c149419988fe06621aac57d0b290d462c0851a8433063c10c434f8afe16920e2c18d0389070e0c681c282cb054c0b2416782a6059a0b6c15302d906a60c581a8834f062c0d341a38316068a0d2c18b03490ba61a1835485c7160c26542b38afa164a142c57d0b2109ee2be858e84b7064412d41a18316068212fc57d0b2d071e1848606836701bc5e8411385d20b8c14e400984be2d840898361050a017c5a88b65001207bc5ac829500c6072c0c681c7096a2da2004c25f16c2044c1b08b290012017c5a8828500c606cc099829516b2051c5fe8b1883670d643ea400986c2024c12f8b610226017c5a88361050a01645808b2916ca018c004827b1806196432f85fd036604d400c865d01a506ce12f8b610226017c5a8836103f62d64197828500b22c040318281036a0acc15b80d304ba051c00c812516310026004800b01a606d409a4189893a061c0c481b2850b0a141b08b1f00ba0db45b042858226097e1b6836083bb039c3bb41139822097c5ac811316c2077461c425f96a20a146088b5916320d840328113069e097c5b6434f96ca2d841a0827b03de300c32a866b0c2a196432f85fd09462c7c1b08065020e04d41408b6503de00e4594832f0566097409242b9896a13da12fc25f181e2c7a12fc10704bd0a166088113186e2d62141c06503f60a5a12fc2990269044e0898b6104be2d4460981dd84f60d845b2849b03ba12fc32a866b0be62dac58f8063020e30d212fcc1116b2097c58f827b16ca126c1a081ef097e195433586150946173a12fc36100ca09ec5b2849b03de097c25f427b86c2)) (q (ReplayFast.packedGroup 6 0x29a451181f108fd26c6286898291b303b43078c748bd7000c2f583970a1a2a722f5c413080a0eac076821f00ee0ad223fc051093a323215ac1050f39000e0548025056a11fc0f185eb18ee00940f1847f005e17b42ec80ed043e0cb400180af072e321c1b18a808bd70ad40f1847f005e17bc1518ad9015200940ab8369065a2c0c029805112fe2dc451342b5843e02a40aa8157056a17ac63d8663008a06741018565080a104c1d682dd02a6097c64a88c1102e236446a851f023626c264ac399148e29d44cc826509a2232263dc0770412286e2b68a1a98df2ccc50bc53b00fd17ae15a80ed043e01dc2f58c810f1e285c2af8a1a942f0b74202825f1146143c268800907b222722f5c21f01520b742098155080a055c3318045091217ac1d68a1718de31ac12f8c7b03ae288c4c98a3b07320f9446a4c7b913a13444514c6f843e287c52381d718dd285e10f82dd05d60a9c0f68c7a856b087c56c80a905ba104c0aa840505d6055c64b82a703da285c15a8663008a17ac1d68c7b84f222742af839914f90ad625486110c0e25c404b82b4942f2b640fc8a1718e3055c5b84a17992e03b410f8077015200944b88c95012e285c2e48537015e0e641b98a04942f01340f6802500fd0ad60f680ed043e00941408c710b92173429b8bc9015e0e645028047132231ec15a82651436157c50b4c97992e07e40fe8a02992f2b6425480ed02aa055c3038611192e198c2f582bf12ee291c307c3990c1d325e2b88a02992b104c20283ab020200241cb879c99270bac207829718d60d42642c3e504ce230a641cc83009200f44854c83922600ec5024ad98a1a140c55c856b15b1301e14a8c0698f705540a4813d140626dc63cc295025d31c607680250826102c202840f00fe014c1b5862298df0e6444e46d181b226321bac399107902a60aa815706ea02a40c586630786008c64186d1043e31ea368c40508260eb4177815305ca255c5648c6f046628cc115874101561b42637c1f90a0e2ad2054c37505de0554172815718e231b43958c6f046a08cc0c68023015231e463dc50312b531e61cc8c92815331b40a986cd0686255c5098a6d014e02a41ca869118f22a8455a80fd18f6078c4904c6f98da31bc0ab80d902aa055c648818d1909324e1a1850314e131b66498c6d12ad31c61ba82ef08260554172840502ae0eb41a18023031a08cc6478c9118de324c63889569927086c10f8a12992332441168229146d3246209840b080a103c4b9822b1319323e0ab80d89913288c114897a98e324fc498893d0452087463743c382aa055c644437586ea31c40aa81571906087410f893d0316008c22e81a503960f0c287894e8787087c1a2894b02ae055410e893d0cc6251c49f8c8f00be129c1e18901005a3232647c46b08ca2f6617782e517b132360ab80d9175e088c06d867299172f9c03f4c89834a062c22e80228e5705540ab872b0e5a008a643cc87072e0e4c4a34c87929e0e645324c858dda008a641c15502ae189e376862686f731f41bd8c81990207340f1890c990327fc0eb890a98fb31f40f281d913fd31f650781cd145d189e3758022878703f45d7437598e205540ab895714660f0c011818b1426086c0e687090c4e0dd45364c198abe0d3a1bac18b12ae104c2028c190e560eac1b98375041930660a986cb0316029c3478093041a0dcc1e48aa08c4f28cc0c58a13039a255c10d870902a61b2c20984050696110c1d685e90e5613ec1ca80a715421a3c3138a8906d21c86049820c8c4f055c253805f0c4d0f0e6388a3312ae13a40ab8343068a29b45448031094e017c1e18a13043612140e68bdb0e4217a21e1ca33068a2a2402f84a7068629b4018845d02ae06940d481cb07862ad4102892101da01fc2e3872189f6189e31d81b11832261a1e1c1cb14660d14544805f094e0d0c536803111f20bbc0a7815305ca11e463e8c81178a16945df8b330c2a0d6c20f838f07ba10ec1f786270786031411482310da202ac3904c8180be129c0ab85f70c3e06c4288898704462a8407e80ce98fb0d0c5368345151212f40e58a3300be00c4490820f01da09b4137807f13522b342e48bb70c7931c62098155080a055c0c6802306860d1422e83ad18e2255c5368a89006231f450981a5039607dc0fc8921156a03b463fc053093611e4506807e98fb0d0c536803102a6086c39686cd072a029c5508c79156a31ec0f18381124131ee1a18a6d090a086c018834515121c2c0ff8c77124131e63488345151207942ea870b0bde024c151892118e7014c03f4c71880a104c1a183ad18e608743968c7b18e210142098343075a08743968c7b05ba134463c896498f708741a182dd080a0e642868a6909a229f463cc7370abe097a63bc053065931ce22e834318e6087c3968399140a06940fc8c758a1a29a2639c93d034a07e4638c50d12a531be0aa81570e421c7c0114c6d843a24f2635c26f034531a6055816098cf10745f04c65975a00fc0b44c6382f205fc3b04c2f86860d1c1d2452f883230ba293c5270a5e11ca630c6290891317e314844a816f02dc0b640a5860a02940b04c5d887221fa62dc315056530d62178c3482d310bc0b444d78832304c26b42a1836a0a8262cc1b5022608ca62bc0b5175905a618a816882cf02d40b34c558b5a0cda629c30f1771) (q (ReplayFast.packedGroup 6 0x9c49e454f89ee169c6264499890e137c25482dd08160b9420284f70b4e0acc2a7834e852b078c22140838006183402a8953123a29a401380ed141a020c5078443090a17bc151832d160601444c18c71145d020e48e8a0d0106125c25984b516f628bc03f85c7191a29f2041c4c7091e020c14a8499009a31c44c14499891e020c1c684c709be28343068a6908160b9403f85c9176e2ccc2408abd0b1a13dc24c834e94fb13ec2f38982941b131c0e581d703c607b45178a0f14a6063425a848f0786324c00784728997072c0eb81ed145e0a5c529449985ba10142aa85510aba2af41598a53090213740f6838d18dd0ad625484f6852b0bbc172815707b213e406882308423154c496405582aa055c02a81f1052a084433182b5004e03b424c8a0d097a126c029807f0b92171c5db8b2b11b2132c28380ff14f92a661df897a94fb29c423c8b33071a0f6a265c43b078a053c062850711f629c423c8bbf16660f741c784ca941b0d9c14a44bd8a0e2a3224cc29502ae05541088663097a29f402a82b501da009c00181f115320d9c24c8497096a289c0288c8d00fe2d8c4bf449988f2131c27c85a1152a12645068027160601fc4bf8051045e289a54cc367153129f61b38a60897b015414a8211056a03b4013815702aa198c0f8805300fe0a8c32d84bd180611dc53a856114f912f602a829504220ad407681f1004e31fa15ac15702aa198c0f88003099a251c016850712b60d9c15a84bd1296126c0298bdf11b112f601683c506ce0ad425e894a84230a541e2805503e2000c2668507042224f44ad802b06ce252c24d8053056a01fc2e38b2b11b212f430cc9470c1b123456c44bd80a623bc0f8814f00fe10ec2e48005176e24c41dc8a0a84230a5402a81f1004e03b41b382110936014c5c8807f0546196c1b8864314090ad606d8baf0b310a5614a8511129d0a5625e815502ae0a543318385082610140ab8155052a198c1d38003091e015401385a503e20d1430684c709ba0ad42e48bb70c3214445328ab10c7a16345544b4f8446323a306c5110a0e2a9214ac0550b4a07c43068b4f0a0e17bc1518511056a2a92108c1f1097a104c2058405081e188c5c8850700a201340278a8d144e25fc4e2860703920a54108461982aa055c0c58663004601144d0861513310ad60138b0300fe014402782b5137231c44b645a581ee03b44a7459981c603b44984591820a2eba02ac0550a0e249222ac915124a0ecc48c40558006131c2d281cb03b207bc4868911096a1844303829716b20a04481892b120e015430b8367122a0fc4251861909ee16442cc84548b4b000c4968b51122624042d286178a2224622d2c4c702ae0d9c48a8bff1256169460c80d91206016430b4c198c2e017c02c890d045e240a30bc155094604c448345a5806211e430b85a5176e17c432d8b33178e31241c6890b1252123c6204bff896216825e3c1e5169d2d46480815502ae2d425b8c35300452d46331890b03ca2d3c2f8865702ae0554331890b03ca11ec6018511122a0d7c48c4ad9873e020a4d8cbc7097d257e4af84b5096228fa4afcad7097228da46cc05306b51f7e0aa8153008a048a3d7c4c717d5153654a8a990a9a2a42338c4a3027a19c23b7c46109c112fe24c84be8bdb05540ab846f17fd01ee2b2807a8bd70e9c270446782aa055c23343ad8a7e30641a840af809e01fa054c2dd080a0e7c2b284e300f715ac15940038152104c202800312ae01ec1d68a6d015e248401d8c6d011e0dd41bf8aa086eb03cc1ca879c8347055c04780d0815f000c054807b14da255c01280af142601140d18ab503e20dd423fc47f0a0e2b2223fcc8f045e11fc5194375800602a403d8a6d004a255c2028413075a02bc509804503462ad40f88077130e2c0c2e48bb70c2a2d4455041a394da02bc50983750912072c0eb81ed034628cc52b84af057e18421baca6d13520dd42e48bb70c7a1594566437581da01fc029836b151102be07681e3088617bc1518375156a02bc6398a8886eb078c22185ef054603b4581807f0a0e261c0288ac9191e08bc51940af83c6110c2f78bc507160da4550407b92ae0094024803d008e31b450989211352078c07680af00f60d2e4e882b582aa04c203dc04f027a01ea057c95703c617242f88bdb169e2d842418ab514ae159c56640ad812e037c05740038152000c056821f082610141ba834b075624641cb80f305690d2e00180a9015a087c20984050bd60d2c1cc83ad107917ae054800306ea0dc448945d983c20794488857112390dd6056821f02a600f401c8375190626644f380f102b61dbc046880d0f5e07340f081e50276288c5238a69036627021bac405082600f41d68039043e0e64087837f0a1e268213ec153102e056c046879d01e627ba087c153102e1f7c08b88d4815b240401e803b007231b42868953015a157c4b240ad926a24f44a382dd05d6257c13e8c848007000c28689530ad62592002c05302ae036411780ad127d000e56c80a9004a000c2f5837500a600142868983191e08bc51780ad83ae129c646400580a60d04076821f004a025c28688d914d201240238a0f134a06140f181990bd217b42f780050bb20a8c056810f00f52366076860e86eb00941ba850d15090dd610f8413080a055c1af83ad11b226c406c822f06ea) (ReplayFast.packedGroup 6 0xe2c5408053039216944a78055069a05540ab818d07921144004848d03fa293c229802306861e8c532445380a6114a246c00904362a041e4848d03660a5c4e48aad07e2227a246c00904360b741758a4f0aca2aa413b82631135114e10d807f065a172424285f114ca2d845bd4451805e01541c5834d095e044417782e503f207142c882348793014c0e581e303da00245278a0903660a5c4d089c90ce22ab21a9c047000500161e48004814302844a541c982aa055c30686630151065e0fc8606800b00141c5891502220ecc492411180060154017838b069a229c1bb8bdc815b24b42c68928808f121c263807b09bd001601785a500aa0e2c1a68047129600140f68571128502861d9895a800b05540ab80a1127a198c05483b312b60ed400289308143014c0018487005601fc2e48bb70f9e251c1d9895b098e137c229893f076a129c6468930808f0154017838b069a000c2098405004e02b414a8047074e298445387de808f00bc05080ad03c604442d2838b02a6072440b879d0e56040402388d5021e065c4ce41c9868600bc2d2815502ae0d4c01181050d1d065e0f1802702ae014c1d9832d00fe11442e485f1032e0364646811b132626b40da81c8822305540ab8709113a1c2c5b88bdc815b00bc02a838b069a000c209840b080a103c0568623004e121c1d98a15098e229c26f8bdd08a62d42056c0a1004e00bc2d2800300aa0e2c1a6841302aa10140ab8663074e044424681cb03f2289c028807f0b92171c29b84fb015a1284368448d913a07b42b88a4a8223014c209802f080a055c0aa8663074e028401385a500aa0e2c1a68003022207b403f83b30b9214dc056848d0da307e445386d0891b104c0178405074e0f344584111804e04442b8848c8da3104c177840b05ca1014207815704661b423efc3b314e112360298027113a075c50f848d0b9201f40aa87df132e04c409e89bc891b14dc05689770c0e0ecc52c411180a6072c0fc8203143e0ed42538c8d12ed0286013802f000601541c5834d090e104c0aa840502ae086c5ff85c90b8e2edc59581111406198c1d388a7091a072c1018a4b00a60282246c15702aa198c1e18045091a0ecc5258a61133a31ac31e8a90891b29c42468a590c7a31ac56a4a038826102c202840f0c46280c0298b5103fa06cc14b89b7094628625a8c05319022d42088cbff0b8e13ec2e4821b004e00bc001805507160d3424381ed16d604441d980a1142a131c45384df17ba114c5a8c9ff076a129c646897088a70d0c16e840505d6103c5a88bea81430ecc1a08bb7004e104c0aa81530816101420781570cc60e9c4538a7116661144229848115aa0ed45c9898d135a323451b81f9014104465db821b082605540a9840502ae281c33183a714c2229c19f8b33151a114c24084a11522289c5c981f9133a028640780a102212dae0f6802f0b4a01541c5834d08260554202815700a601445138a070cc607e41d38b6a97ff086c01785a500aa0e2c1a68bff00a601440278a27140e27140fc83c303660114525899d03da05240004bff804e00bc2d28ac5848a01fa246ca1514b228244d6434d82aa055c4a9848d04362b12088cbb70b6e04441a6448d92a6247454e8a850b4a05540ab848d158b283c3318384891b0f24029802702ae078c1d9807f065a2ae42e484510a6e02b44c18c8d01b208bc517438b805e01541b58a9d0716142455c438b805e01541b5891d153a254c0ab8155068a2b140c68023004a000c2098405091a0e9c5348295141e131c24784e0852b0e2c14a448d8006131c0ab8155068a2b140c68023091a0d4c2704bdf8ae224422b3c48705d6103c26384730ace156c1a84b7b808e26825b1c50914c92b161b58ac496a3148c1a8855305652d3e0138b4f1456288c4ff844307172ecc1c54b4f804e014403f85c90b8e17c427d84a1142a110c5384ac5805e01540aa815712a6247454e8a2f004e03b40eb8051158a29a43318a0f041a086c3c78101065a11446464ac580a2075c0768027072a01fc2e485c7176e13ec59984510bce06c45a789828997322c250402f86ce00ba041c0ff0f2100be02a802f12a6020c00182ef05ca2a145a88233046a0dc40c68a85123a014c076802702aa055c53484fd13e2132c03f85c9176e17c414a8a0f091e2b1427184e10b1a11ac55e80230c7a01144d244cb80a605540f181ed0996283c5298ac116b226940a2807d0b8e2cac2518c7913992d660aa8153008a09b40904b5180aa00bc0418ab902ae0efc06c898295b3075c558ca37144e28361df89728f3f1fb422745998466323a054c027005a251a017c083000602a40178a0d05de0b941ec84fd046a1664558879f048208f43cd479f8f3e1e52558c59905de0b9411a82dd1562324425781c503fa0cd2558c795048a13143c8479f84921e7a506c003117701ec27147a3890a0cb224cc1e303da280a017c0830006121c480807b09c6137c230815702aa11b42358023005e157c496402f924a0bbc172802f09fa240c11a822d093113f61ec8bae893324a416e82eb038a07e40fe890b122209dc10d8263117500be48989290902249417782e5121a08cc1158c8f1206037c02b8499121a242c640802f09fa128224cc9291226011448283e507b21e8a041c003098e1264041407b85ba101403d460d8056)))) (q (q (ReplayFast.packedGroup 6 0xb940e48925046608ac108815a8393039c00280ab1206029c07881c883f7168419e41c9898e12a427c8069120e01ac4868911050e0bac172829b019a1dfa0d1c017002a131c239800705ba1014175840f09be06a429382b30b420d42078c015002e12a42b340e7800a02ac481806b121a029c48080e704562494111891d03b201a4483806d01e2143449040f1922a131c2f284f9096224aa073c90300d62474036806901ce083c07880cd0aba056e483890d122a0b94175892b054a0fc414688dc81e3240c035890d03b2012c0368915094e06c428689210bea17c45e3890b091e01a4483800702a606a413689051212056c09d876081cf01ac48681d9105603343bb40ab800a02ac48a807301cd037e2598c20815703c407380df045a249425a82231202029c1b880ab122504460aa81530245043e1c7845681e30ed448c40df800a039c0628901014e0b740a982e501be06dc07f890903ba1dac2ec815b121624145ac833512220cbc3c040df818a037a073c0c505de0b9448682310452037e05380ff0ef502ae610860f1241029e053800501ea03c4073890100c224c2053c0051276037c076896f00c22422002c02f06fe0012048c45d08be008a023ca15077e25c201ec5ad067100be002800308261014017818d08a20e9c01e84b50122011c54e81ff01561842023c005005e0634048803d096a000c0aa8157014e1844023848f0076069c01186e903de0afc52740478122253c017803d014e181c4c080df000a06342288413080a0e9c0a98047001207942f581c8814f0014017818d08a202444a78003007a131c2098405074e05540ab81fb03ee011c053802308ba1382053c009149e0b740a982eb007202344d0827504fa098440a80a70f2d0246002802f031a1144048810f039607fc0fb851114d2283c1ca8031043612145ed8bb31665043e2888003005e104c2028005031a11441d3803d096a18440558607012205540ab8a69072a04441a28023007600e450789a50436043a088c98301a30ed454240ab896a131c20582e501550246017803d096a000c2638413080a00140c68451074e102c17280910c2214444a980ab890e153c26e4091800a00bc0ff848c807b00f404889530143141c4ad4091800a00bc01e80d103ee068c04880a1015603a2050c413000a00bc202818d08a20e9c01e80d10346024400180a1022102460c6815502ae0d14048802281a300f406881a3954a141c54e40d1800a00bc01e80d1082610140c68451074e000c088848d06ea2d8c53840a181420dd43ef8a60822305540ab802308ba11ac27040d182220344023411180760f0a068c48d0436186a055c21b07662852023c94f0436002201ec2ef05ca00bc257800503fe071411a8611031a05540ab836f01a2023c0118047007a1bdc05580f382e21aa2055c9ef13d60ecc4fc404785ba0b94605403d82a61b12017c03d0a6e00f45d7804702220014017836501d202aa017c03d000a00bc088804706a631f42098405074e0d340aa81570346164401140e98826102c202840f1296086c31140ab8dd6114201ec2ef022200bc002800305ca08c407480ab1922192c63e837b0436114c5e385ef178a00f430a8c88807b03cc01e84510d1e024c0e44453930608a4517437b93fe08a44b840ab81d20b941778231008e0444002815306f61c7c367821b0156281c39f836517b90dee002837b08a305540ab8343007a008a1bdc02f01d203cc0238111000a104c0aa8153081610142078157074e0d3401185eb18fa0dbc51381cd0c4503a617282ef0462011c088802f000a252c49f8931127a0734074822906f50f262d382b286f70d140aa815706f6008c38680930d250dee04780910f21011e01780470792011c2098453022200bc002840506f60e9c22883950b4a166410d8375811e0dd22d2c5a50e550dee17282ef046203cc0aa8157007a119c011846d06f613e464845a5843616661da897086f71a4c049837b0e19011e2298111005e00140018413080a011c29b83530b4a0e9c63e80f302a616642f5c091011e1db43c980ab0f1d16660aa81570b3116960aa8157007a16660118c7d175e164604986e68a6f0bbc1728598808f0d5c2888953008e0282246c51112a5114e0018413080a0d0c22e846b0bd5044601780050006104c177815505ca10140ab818b0cc600ec1d3846700460d3408882310792114c6108c9088a71d041ca8451876a25ea1e4c3b512610446017815702aa198c2098405074e062c002803b0046000c088893f175e024c1c1895303b21ba2088c15702aa062c01d80230cc6123c0888a230076054c4f383c90402069c136899902b61b240ec857114d10f264f382dd05ca0cd4523838b865e1bda1a6c34512962984088c3950df100be4a7802f01e227ba017ca2b129e00140aa815302ae00bc08881d9039a075454e8009149e062c331803b14120cec0118a6513422aa41f286dd02b627ba088c00502aa055c4f78111031600ec01180930dd104464a7800502aa055c004821b0222189a0e4c15502ae1c2438580228223054c01c808d1342056c406405589ee15b41a7402f975e28ac4a7800505de055417281570462260411486950d26008c01d800904361e52002c2ef05ca055c017838b000a2a040888aa500aa08cc06c83bf1301015601780051232) (ReplayFast.packedGroup 6 0xbc4f181ef13e1039e1d08bf481c32ebc07c8004805f00bc068c007006e001205dc56f056502460aa8157012101560aa815708d611b4011402f817600bc032857118f900be05d837f0396025401780f900aa0e0c63e405588ce072c177815508160b940ab818d052e07140118235068a11ac2ff81e500aa034206ec3b5130502ee0e58087891e069203ec4b109f1000e0018aa104fe021c5448053028a29b403e8a13006a000c550815306fa2ad40f580bb010201fc0b789f4817701f4509800315420df455a81eb010e2a240a28a6d090a2db2043c00306ce2a8203ec0031542038405d8045135200ec4908025028a29b402980e70c7a2b3403e85c716560374251808681bb02ec003834a80fb000c550837d156a037405d803b1242014c02289a9004a01fc03e81df03e604f452b8c0713a1039e06e80bb0076248402980451352009400381550c2616c403e813d0262274206ec0bb00762484003804112ae036c06e80e68177000c55080bb06fa2ad205dc003154202ec13fc37f124102ee0018aa1017603861b38a88817707c424d814514da11e405d8b19013e0514029849b14da00b419f800311f2053c4c380e101b601fc00285c90b8e01a403584fb1656274451988d90a0e09fc1f6843b025a1702070c053028a29b401682950b8e038403f429580a613ec5d780d500d6088c0d88a328177014c0a28a6d005a000c550815302ae255c14a898701f602ec27e838d00d62ccc06a8a330c1603be11180ee852b0514536800311f2053c071819780a600b403f85c90b8e0ef41dc8bb71656165c46c414580060dc455040ef89f606c2075c1d70452050c143838917ce06b2073cbaf130d03960a981570171038607589f4810f15445684003810e261c1bd82950005028e0aa8157031a01cc0114003878a101420983a5010e000c4ab80a30206054c0ab80370181028e1e2800301ca255a043c0a300da021c509800312ae0f1407280f91242078c015836b08fe2ad2051c0871426000c4ab83c501ca03e449081e30056036c051815502ae2a24070805300fe28cc2e3818d00d62cac0118043007e29b41c289a9090a058c52b81b303fa274430382970946197a070c00312ae0f1404380e501f22484509802b0826054c2028157039a017c2538c8d000e030407083a481cb104c0a9840502ae02fc05c80430749028e0a9840502ae003c61780c0810f000c4ab83c5082605542028157031601040518a33010e198c0118a6d074a0d145fa8a8900be129c07280f9124200b40eb8c8c81cb000c4ab815700820554043818b00460d140a24087810e03861bb8196810f039402580a30006255c02083c5082610141d28bf501b603844e880ef010e24840738203070903860728a8900d20382077c00312ae01041e2840508260e945fa80db14da0394544804b014604a41da898701f224840738385091203bc0d340e58096028c519806700da01c4490898713a2039414a8a6d005a08a40eb851100fe2ad42e384fb036206b4252828715a2156c52b429586c6065e2888ab48147028c0358073028b0dec4c340ef805a282413789a9159a04f4613863c8147000c4ab8041031605540ab8023068a2a2405180e1876a261a051c00312ae055c02083c5080a104c0aa8663074a062c011834515122fd407c8385032e0ecc5644003813e03844c3800306ca28ca001c33d124201440d58295004e03bc07089870006072c0ed81df14ae28244d480a300da01a454489d1027a01f42e38b2b0946156c56840a3852a28244d48489067a248401380ef02aa055c3318a6d13ea051403e85c9176e18f46358acc80070a5419e892101de03844c383c5013e0ba455a8003004e014403f85c7165613ec2e481ab030e104c202809f0756054c0368069151227440738341094e0d641ad8203025a20bc3fa80a30b6d0ba619e892101de009c028807f0b922edc14a83c50826101404f83ab0c2a0ba45364295867a24845098295156a07ac1b78a3300a22e421b7c0e1130e027c1b2c06b00050a56509829506ee29b214ac33d1242009c14a433d81c2261c04f8061000503861e28413080a027c1d5815502ae03841ba8921071e28cc1da8a89068a019c1b28a6d06de0e5455a833d0046062c34d8a130126074c373433d82a600ec19e85ea871f0dd4490809f00ca000a1bac09f06ea0014039837b876a2a221baca3306ea076c0ef857114ad0dd604b80e1009a28cc58183538b8e08a42ed80c8869b08a43d0433d83a6284a0efca3303be2ad2152caa5094228aa146c4290612162a13ec1d7148509860ff8198811f05540ab808f0046054c13086d90d4605fc36f42618dea05c43534211876e256a0ffc3b703930ed454641998826102c202840f130226341d9897e81a3260c0688a9c82b707b450f40e7946627445448a57094e17e2055c0050156240c035890d00d2241c07382110332080c48882871202056c490821f05ba0bac172829b014e1e6406688bd04820cd446541998422001400380ab120601ac073815b03922484480806d122a24340348907121608240cc85e909f607fc1ac4211800a001c055890300d6039c0ad81c9124224040368915121a01a44838667121606642f484fb0bae0d6448881ff851a156c49541c98396199c640415b81ce0014055890300da01ac486806905de)) (q (ReplayFast.packedGroup 6 0xbc0a980bf01b603bc2e4807f00a601440278a61133a281c51389c508f2058c6038a4a81df00bc00185f101de2664502847b03361384133848b14e903be5db802f08f203bc4ce8a0702c618f45258569152103be23c833f005e053c029849b00fe171c595835b01f615e42bd88f5030a16ca050c0670142036c00184130816101420780e301ee141c4c68aa501ce001c5d740a180ce03bc25e809f005e000c0a78053093601fc2e485c7176e2cac1ad850711f6044405080fb887611e428880fb1665044647d843b013e053c021804114e2285423c87cf0a2203ee1c3859681e70e841d18a6481df000c012802d0a0e028206bc15302ae01f453040a182a6055c03e8a70810703ec5d7407d8746030203ac051000e00946464067800a01d4035806702b600bc002807500d6019c0e1807d0106009c0504083800a012c053802f00fe171c27d83af09de0014025802f093a029c03f85c709f62dbc59585c905de0b94035823300d2031403b814f151a274c47d834106b610ec1f6812d01aa04141e283710b8229c203ec0050096029c4a98a2f1572009c265406780ea000c263800500d201ac0e1804b014e00bc06b80671296289c4e2802700fe171c27d83af181a088c03e8a9480cf00bc05380050096070c03a806b00d2000c263806701ae03bc04184b10b422592077c003098e0314017802700fe17242e382a309f62cac32d80ef13720ebc111807d13b2312404289d70ad226f2077c49b06b610ec1a083c50006131c274802f029e128c1f680ef075e0d64111812d00fa23fc2e0837114f103be274800312be28fc2d08a4281af2a144a98a2f139a009c25385e500fe2b042e380ef00f9019e00184c7000a01d4034806b038600bc03380d7150a28bc4e685e500fa2b0206bc0050096001c053802f01ae17dc151807f004e00a4088893481af00bc0e1807500ce000c263800500d201ac03e80d7144e27146068a9481af001403a806900d600bc2888a2b139217945564067800a01a4035804b0446035c5428a2700ce0eba06bc0050096029c06b8953145e009c253867281af001402580a70a22035a033c0050096029c2fb82a300fe0004013806681af253c515802719160eba041c937127e17944b140758386020c03a80d7150903a620582e505d6103c1a8858d069d035e4bf802f1296000c58185c709f6187c513848f000a001c07484bc80eb000c041848f0386001402580a7005e065c03a806f01ae009c03f85c705462cac32d81b701e6141c4c540f380de25b4274851101e506de002806f0006123c00383b5077e03cc4e980e9898e12d407440f38096000c2478015094603cc0db81ab12be00bc0018a65154a2ab4263849118922aa20dbc1ab12be005c001837114e229e426384f70a7e2faa079c02f0c01035e24d802f029e23bc49880f30b92171c5db8b2b06b60ee41de83b5129e0dc40548a0b128d01d603a80a9004e24c41da8371129d01d603b800500ea012c053802f00fe171c27d80d712e60d64140813281af001402580a7005e01fc2e382a30cb613ec2e48bb705ca0bbc118802f076a000c20582e50c3e2ac451584c701ae01f41a78c49147616341b884dd14460e3440f4197800a012c053802f12a6260c013807f0b8e13ec0cb89cd00de28bc25385e6832f260c0028083038601dc09480750006001c1df8ab9096a131c24780e997ae0692041c1c3000a012c053802f05de0b94306807f0b9217c40748083044608c411a81b7032e283c4a9821b1051065e0538005009600bc306807f0b8e176c0cb897116ca24f20cbc0a7000a012c23d802f0936000c0a78b910a2223bc49881970c32253a074ca8501d217545034083800a020c03b820d037a012c01781df03c6011c5c880a083c7308400141df800a01dc10681bd00de029c025802f0c1a000c03f85c7165617242f88015141e254c4c189cd08860cb41df84a314d2120c55c8ac10c822af2041c077014e00bc04180a700ee03fc0eac23d0f1d070e172800500da0bbc039823100e2029c00180df005e070c4c585071305070e07985c709f6056c2f987d31571056e5178507146d05164c0894f145603cc04b835281e70004581806681e318d42c5402f8006072c078802f01e6123c0438005000e0692079c1f103c6283a017c0f1005e072c055891d010e079448540f18396121c079818b010e001400b80f1095630ac0e580f3010e00bc055815b028a07b452c4145805e072c07980870156056c002814500e6075403583bf038507560f68a4a838707b44bb415b8ab603c60ad802f039603cc04380ab000a01bc0388069028a03c456c415b82b603cc0e58087005e02ac25781450ada09f20adc0f30396021c0028007090e069c01780ab02b615b407882bf04fa0bbc172806b046a070a0adc1cb090e03cc0438005000e069c00b802f0156062c17782e505d6103c14f814500d6070c11a84c708e614941a8414583ae056a043c041010d03ce01780f3121600bc0f08bde81e7078c50d8498817715a405d4037806e2962047c5b90a41019e49d813f126d00de1df8976805f0dfc172803700c20bbc032823100ce001c01781cb010e31f4047864b04c1023e51581d5149d00de0a282e5005e0b7419a81cb000a00dc04a80f3011d05be0cc81ff077e2a92079c1530dee03cc36241458706) (q (ReplayFast.packedGroup 6 0x54c0ab8a2700a200dc04380d7040603040168a4b071a01fc2e485c7176e13ec59980850902153201bc073008e289c0288a8101ee01b4003802f140e00ac0388a60805700ac03f85c9176e054c0ab80370f9d01c61bb804c80db011c0038003009a00bc00280a7002e026403d807d014601b41b18071114e2d3c108893080fb00bc0038047000a029c04c807b0096005400b8003009a121c4a5802700fe171c27d80a900d6289c2508a8d098e12a403e40a980860982038c02f000e011c00280a7013201ec0258017009a01dc17782e5014601c403683630462040405480e9016624fc49b893101d6250a059c0b30cca288a059c0c50166270405f896c81d3029c01782030eed03165238977017f0e541a640b385ca0bac153828701d60a6c4bd83950f49026602580171502028c038806d028901ee5ee80050096029c023804d005e000c1b1894b004e01fc2e384fb0086012c54684a1144e01ac1304047809a011c03d8377015101ee0268047005600b403d8377140901f627b84dd010611ca03dc003009a001c023802d00a605540a981570316021c03a8203018202e41d180f301b6288c52384a7076a17e44bd89c100d2279c011814b0d51019e0a9815706e6033c0544047800e000c0a9815700fa033c03d807d06ae001c026802f008e05bc0018075031a027c0aa815700d62fcc01180d901b60d0c0338053005e01fc2e38b2b0b922edc0a78aa511ee2994004849f0f9e12141ad83870776165a03ac1f9010d019e029802f01b601fc2e38b2b02ae05540c68023076627e4017815505ba156456b84a313a606cc09c8a5917de06d41978710808f027c029834105de053c172823300ce01d4062853701aa01a406d807f0b92171c2e584fb1656163c02382a506b60ecc1d888fb146e274c0c3836106b204fc1f68227044a0a2c09680990b6d01d61ab819904c201d4515407b8006013424384c709be01ec02640a18952131c23784710141020e26382dd080a020a03ec003009a01f4021c043000901f6026807d0826102c202840f016626341da837d154902ce1d983bf06fa260203ec00500d60bbc172823301aa01dc1be810480cf127c2538a36808f27e425089de8087005400b8487098e12a423984f708160b94175840f075900de1c680c0800f001c0028041007e010c012804d005e0bbc172807300fa12bc05f80b3046a07140fe80e900a600dc07780fb00ce011a07dca9914e103be0038005007e26b41df896880cf019c0a482e10bdd03a6530899d140e25fc525848501c6058a059c04d000e00145d780b31176000a073c1790f5502fe026807d095e003c0018487098e02fc5f5407d80fa01cc006800f0006013424380e7000e289c51b8537141901f6039800d001e000c0268487005e0df403e80e7898e12a423980bf89be131c006800f01430b7420284f7010707ec074407d835600940038537033201d602881ab01c601fc2e384fb09420724152407386d60132033c4850cd90136033802f009a01f4534802d00e628bc05f8a850106039c253805100fe01d453e85c6810701340398a2f00a2019c03e8a69005a01dc01780030106028403f8a0f0b92123c04381a9176e083c136826f134a18f455e40bf809a01cc517805100ce01f4534802d005e000c0a98157017e001c0368083130601fc2e485c7176e13ec060863b01bf0e3431b40bf868a0134033815502ae02fc507818b0082008a05fc06700e60134517802f00a201f4534802d01de01fc2e485f1176e01dc0a98193090a02841068bbf033600fc4d2811902361eb2039c04d00ce01f4534802f01be0d140518073007e01044d28a0f090a03bc0b180bf14a6013c60389cc81df036c0718baf130502fe026806700fa29a406f8345014601045078485007e02fc4d240df80fa01dc001815302ae2a1406f8a0f008203041d0838481bf014c03e8a69014200fc4d280df01cf03d44f840df890a014c05fc02d005e01fc0b185c914a62edc31e85691579028603e8a69090a00b4017800302a6055c041807f0b922edc57380c08107036c07b80e7153901f6001815302ae010c03e404d80ce000c0a981570a220134012802d01dd013628880a100ce00bc001815302ae03ec0268007009601b406781111455013607d85110142019c001804d010628ac02880be81070bbc17280df010608c205fc49d017d04464c080e3191617ca05fc02f00060bbc17280df191a08c2026c0fb0a22019c017813d192202fc026811101c601fa088c5c709f60ebc0ad40fb8a22028403380fb022201cc07180be822301cc638836701c6260207dc02f0142019c039851100ee000c0a980fb0b922edc088818518e20d9c5af41858a0e0d9c552413d818a02fa07dc07300fe013407d8c71017f141c05f40fb809a0d9c4c040bf8826102c202840f131a020c55240a180ce01dc00180a1017e0094016813d078a03ec1d18384827b000c0a9815701df03cc06040bf82a6055c05f80ef01b602e2077c511017e00bc00180ef00a601fc2e48bb701f604461c6881f01e503ee0a98157018103be001815302ae2a04067c3a1018102fe00184c7005e001c01f80bf071a02cc0678bb7103e144407940cf819e05542e4807f0102038c5d7813112d204f44b640cf82ae014c028804d144e25fc11780ce817f010401f8043013e) (ReplayFast.packedGroup 6 0x28e41df8a28869b11e423b8a7686970f4419fc4d101e105961868164867b1fb40e24337860e134c078432d822e05cc0a2862900cd03f607e80d4804f009c0eb8c4683cf01440eb807e83b7177c0e8c647089d073e0e88ae915da073c57541d183a2079c0ed8b5483a32d740e88b78850b0c3c14241df84a2077a180c5ad18a50bf619585a285c7136417142fb8142147c6164139857e04e2088c31f022102b618080ac85e701a432e40f1883603c2177c6c502e61aa2175c80b02e61f32174c7b702e61fd2152c439054a1122172c439086a224a170c4390f1901be0378bfc85bb12ec23942a59836191214bc019001602f214ac42f04bd0a4e18d80ce851f0c2c5f7428b8836105c3ad427f8836105c475427d8bf61d8c0b9876a84f7106420b874e84eb0c4c293825e80c710e403141058eee05f43db40f3862203cc13c827703160412134c18b04d109c624783fc84d7106c20e8419104509a60c6820881cf039c3e081730ffd039e0bf80e684cb0ca42a4821284770bf417d82ff103502ae05581750ee605cc3b34239847208ea11fc41b0832221211dc83b109a08ec3c0404b816a012a11cc239106a08fc3bc42398472091c3bd42618df21bb4619870482f705ec3b1817f0f0103ae2e783f48023004407541c18916138209bc4290382174a089c30d026d015616281b50226015212cc1171629095604f8bac83f70c3c19081fa8357180c33d81aa846b0bfc2c5422d82322e7a038c2c500e1089e0b48c65024907260e48650844b123c26e42198b562fa20e1c301022a070c054421384b20a7206fc31b01bd08461668c1e841b0c0c06e41ff82be2e9c05041fd8316063410541fb8b5a2f920efc12b03bd07ce162829c83d710ac0f541ed8496210a0f5c4db0a5209ea0f4c42b06aa0acc26c84db0991078e256847283ab0c240ea41df863a14e4147806c83ab177c5cc865104ca071a0e4c267038d057e18084230236057a0e2c3170661070e2f0859504d1070633b85c3015106de00580130129066e1898bd482df0c4c0ad8336827b066c09e816f03670c8c18982c918a906ae18d8c1681c313cc07041638626058c12f41a3803a003c05c413d912a066c2f1819b0592066c0b781a306560c2c09e41a390de210c44b888b063a0c1c26984211845066e127824b11a1037e06f859e8333123c26f419784a614b429280d68327160c29e418988560c4c29583c882b7056c04141878a56169c04140b7885a0c4405b41858ea21d4c011418184ea124c13c416f908608ec42a416384ee123c080415b84e205a20abc423022e057a0aac46508d613da0a7c00f0042048a0a2c3090ca104fe0f480c8827b16ac19b413984a6151414e4137864a0cda094c129173904b621283970b15049e18b82ad0661047e21e80c4823b169c2a281370565044621f84f081bf037c34240f3832203ca084cba7009902de08f80b6811f144c0474105823a047c011408f811e025a080c27704f201140d240fb8e621ccc23940f384aa008a077cba304320bd2075c019026903a62168b45074205aa072c3db1689038627a847281bf171419840dd89a21462052c5d308522e9c05240d788e603440e0829c81a315042a38472819f15dc10940c9890a19a2062c31f09e102fe23b84be81670f1c29740ad82e6319a055c18118c502a61808be080af015c31d407b860a01ea036c31d00d9013e189804e809b0c2402640a7806a1f3a051c05f06c10286210858881330c3c6284097806618f2048c1d90c3d022e02e84a2808709ac0214083885e316a024c049052501f620c83d1089501ee2138c6880eb0c2421485df1732057c60a81c680e7108408b830902bd01c60da8c0080db10f45e7406b8a8a0a7a033c4350bf901961e6817f07e9018e2248bd30b390156193862a809f14ac142404d88520582025c42d02d5011e2a18c288087042428b404180a20eba01bc063178500be263802b896613da012c2870311001e1cf84dc800b001c1b68004800f0014003836706d62464288891c800b00ac012837f01a200145428a9d005e0ed40708982805f018406e4005805e0bbc1728037000a029c0448065011601840ea82310f2100de01780e5012603e404480910bda015423385070a222a945ec86e917d500960158007123a185c00380ab0006054c0ab83710742244c0608007015611e400183a1005e009401f8041120a242c27180ad0c7a099c2dd402b800e0e0c1be84550ae212a4001800707060ddc48980ab090e00bc0aa82dd05ca055c48885650056062c02081a30046242419a838a80572444485803505e6104c0aa82dd08160bac2078277125218842f78bc50c7a049c4824007809a00ac1b48003009a001c015806706e6011c243802f14c200dc00280a7002e0054025807f0b92171c5db84fb008601ac51384a1151a131c25484f708e613e4041822309ba037c0d84043808e000c0268007005600dc4a58067014e00bc002804b00fe171c2ed897f0086025c546822d019100de001815302ae033a015c04700e62a040158509151900ae039804700060134036803700ea281c257818d000e121c01784c7005629841a183a308e6028426e402b831a2a0407b815505ba0b940ab802b0096013c01189c5036627ac19a8a4b065e052c35a4037808e01cc54080f700da001c001804d005e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec404b402f8b0616041a282dc8053143c2888001004e07e42c08a87156e14241a2848f0f5e2aea008c57f09ed000601b8001004e07e448f85830afe141c15c89268003009c0fc80010b0616040088343092a2fac55d83710359004601381f9000207d40298a6b005a00442e385cd16562f240038abb077e261401489cf01160da2014ca5503960b7c173857f028e0cd44f9832f056e0a040c18abb093e23640208ac30a721fc2008c02703f2078c07e40078b0615fc15c4001804e072c2c18581093600bc1a1849517d600042c1857d08ea14442838aa7000e2b2a000c049004e00bc1b084b9037a06ec0dc85830b0212541a18beb03961954595865b0546004432d82a301ee0ecc000814b13f5004602980110052016409a810706e2268a02cc05901160dc45574011810201fc0a4814301b6038c008805986e2272a008c011026a034c083896a8093009c01785830b0212541a18beb03ea141c52d402f80a6009c0fa81cb005e01245248a5d00be0674300802d0cae196c5db82a3103e01fc1c680db01da038c4a28bf712f10126017849b039615cc024802d012223f402c814900d1024623c802d0396017c1398c09005a126c2b9814911e201a630086570caa2edc5958069103e236420f83dd07d20e1c21d851a80bf124c2c0857d0a6101260178a770926009c2c0857f0a1a29bc2838a7302aa1eba020c5810afe12e414c854a805f126c01381f5039600bc31f865b0546010400080f513d1010602f8a48805f072c01381f5005e126c029802d00d2207c1ef8c490caa196c59582a311b22ca403f83cb008203d44f24041829603b447983870876107c2b984570c3a14341ce402f88ee310a013c037039606bc0d88027121e00bc5128041145201242ae8a40809315a451e80bf0cae19545db8b2b012e022c4ca89bb008a2c02020c02d0ad228f42ae8a41017e195c32d8bb70546025c4ca804504da0d9c0928a2d020e03dc05789ba805f009c0d8851106e228b2013c027006e06bc2b7892e804f06bc10181b1004e0d340d8804109f619540e58c03005d009e0d880410bee0a8c27d8655005e0144013850d036206bc0e58c0308ee0804024406988f23092017c1af005e0b2c024402f808217dc15185f5176e06c40e58069005e1444533402f80a215fc016881f00fe0f5454185070a1a2a9c0178aa280d301042fa8bb70362160c2be836714c61434016881f15160e341124041835e080c0d881f7040a08ac02881cb036207dc32d82a3004e19542508091093a2dbc1408041044629cc4be8949013608cc60689c300d209bc531865301b62f0c03f8029133509be2c1857f06dd08ce53985830afe0d9453d422b836207dc102865b05460104016824303cd08161a681cb16cd080e2c0857d04de124c29841f780a206c40e584a106e207dc1a84201892a160c2be826f159e25841d184e483ef06c4020822317f506c60d782030361078e07a89f2836315bc56341af806e131410741ad87662a7a0a3c14b13e503f60e5807e814715ac54d40858b0616041a281e280bf052c4f4405b8afe0552015c57f0055016623c8b6880af039c3e4887b02e2201a01bc205006e015c1b68a8680af00dc10281cb06d613ec1008a5503ee28c402c89cf0afe017c25380a306b2128402b8223050202142348aba80b3160c2bf805b0cd60a1c2508497035a0d7c55d403786d613ec10081f703960b9c17680370536016407e89bf028e276c144835906da271a0a3c57f06da271c02f80a30942088c23489d481fb12742c1857f00b619ac60681b10942296c52f822306c901660fb82ed05ce080401b829b06d62cac17885810afe26ec1b68a29011629042a584b104660d3c51c8975076603f4516403783ee00dc1b68354806f072c1b584fb0b0215fc01b8059012206c45b78223050202140a384b70a95051e0e584fb09422dbc14080910822160420484030afe10342a584b1151e06bc4c640858502072c1b58201010a25e41b68147149902160e5836b09f602145ca898e835f072c0a3c09305e501660fb820105ce0bb41b98059053a04ca02cc5830afe2eaa01bc03706ba00dc0e581f704020dac27d85830afe016402f8147035e08ac1b28a8e835f017c1ba81cb05be0b9c0d78281066a0ddc19783790fc5051e178858105ce15fc1118233035e12c4140854a80b307dc01b858305e20b9c2bf8059175608ca02cca2900b225d404980d4806f072c0fb820106b619645e4836d06ea0bb4173829d03960b7c2bf833506ee0cbc1bd8a41028e00dc3f885390fd5051e15b8037828e00dc4ca437b80be2a5c14482b706f3051c01b899e86ef27b402f89e086eb293402f8a2086e7141c51c436f896613fa1b5c655040207dc10281cb05ce0bb41ad8a5514620db4543836b0a661794144829d139e00dc4d38a5505be0b9c19a89f3065e051c3f3436b840a072c0fb865506b60da65618555158d0d9625884fe86c3160c2c0818b06861254239435f844613fa1adc5830b02062c1ad834506c2125423984b30a0e14441af8aa686c30d142c1858103160d8423984970966190c2838a7286c7141c5654361891e124c1b0849d0a1a28d21b0c50d0c7e2b3a1adc37906aa18fc1ad8a930ac22a6a1adc63f0c0229dc2b08a7e86ab126c24e8a2886a7141c54743518a222a9a1a7c4fb0122) (ReplayFast.packedGroup 6 0x19dc00189f70b862e840a2843307c2115a014c027085211340208033005e0d0c32385df173200a4026828d013e13341d483d90075010601780410c8e177c5cc804d07320a32020c02708521132019c02707ea00bc32380290e9d00be0178033004e01043ac402f805e0f64019803b8d3a02943974033805e009c21481ff00660f6401884370896191c2ef80730d1202943574033804e10a40a88575007610dc22586450c8e177c5cc8145009a071c14683e308ae0e44019404180821d3a01dc309085200ea020c30908520d2c06e84d107f60e6a017c02706862cea013c3090852009c017803b8eba1afc3ac83dd02ae045c2f0862f07cd00be214803b005e074201dc42903a20f141a185df009a027c5cc828d099a0ea4019874e806f0c2c19c403380e61ada013c027078a00cc3ac8429089e191c5cc828d0686177c026809f099a0ea43a74033861210a4235846508ba11bc0148647089e1afc0ab85d10cf2174c07d40318d3e04f43a5402f8612177c5cc812d0099009e1ca8393004d00ae5d3828c8053177c5cc814507ca071a013c1090519009622c876e8023046408a8810800f0c1c269841b0b1500060138011000212ec58f40018052004400380250002142c5358a31005a11f41c980f7005e2cca014c0330022001c55b851100010046012807700020f141c28011014500960088025000e00041e280590a1e01145454025800200440128a870066142c5454025804a00a401880330b0600ac565403380020f1402c804480631414000402986da247a012c36d0002142c48f4001808200940088029150e130400880010b0615fc28184f7151d00a61b38024800300441b38a63151600040148271122d00a60008087129a00c40148a870b0615fc0768507151e011415c838d1452207c017c53b03cd00a60008087129a123c2c185810afe062c02f8381122e03b40148a29095e11cc1ec81550d4213ac547402981da160c2bf81d700a2079c2e384fb09420ad454740258b0615f402c803700222a0c0038088802301fc012802f00b6004454f805d15560184000848f03e207bc0ec891b14a228b401d8283010200a455780331345018602d807f15460044044405d83e207bc48d833b14a1004603f80590912017c02d807f154600442818aa68023160c254801080b7160c2bf805b056a01fc02c804500ba143c55b405d80fe0164022805b004a00042bf805d00762ea40d2405d8a16021202dc3b300fe0164022850f159500ce12e808e805f01fc02c85830afa00cc5358489005e00cc535807f14ce160c2bf8501056a29ca019c07f14ce009400083b3076a29cc4be860703b22892017c4dd14dd009603f802500b2160c2be802f044a29ba017c07f004a299c017850b14d500be244807f004a299c2c185810316140453984a900b611ca012c07f00b200042c18581031600bc012848900660e4c0344033804a01fc0454025805e009403f8059000215f4019849300ba142c55583e500c1017654f8abf07260f944564033805e11f4012803300fe01641a080010b0616042be857f0316017454f839311661c5438988b51666133c239860b0a02125c27d8abb0b662fac2588a31158614d41ac405d8a1a00be03f80590b0615f40178037844a2a8a017c02500fe01640488037012e017424083e5008a2adc1c1802e812f043400082df0806027c1ca816d115a203c08b87d0806f0094048864d0c0200dc02e40918ac21594563864d15a60004043896680bb0004567808712c100be000802f010e248c029802d184a03dc50b404180fe01640228040804b01fc012805d1236014c016809112a2022c54f86010cb60a8c62340698e2a01a2048c00100fe021c5518089011715ac55940898a1a2a7a02ec02500fe016402e4061916e1344456405d808a01041c18a9e808b160c2be8224804b022c0488025008a0004333402f8912160c2be84dd12b100961c98395012e00045a9804500fe0d5c1c2809b005e030c09181b700c225144b089551272120402e8025076602244a0860712b90186000808701f20ed44c4402f872a0e4c0008045005e02540308089010e26240ee89f681130ed4499402f80022d4c022802f0111026e0008b9a812f000404b4091811601fc02c8001115a024404bc26d17350246045807f00b2000438a857d11662d4c02283570b0616040c580970a3e229445788b10fa20cb4407809b01220e1204dc8b10e2a02241e7879281130b7c201808901e602c40b540978116000403f80590afa2d4c2c18097157e142c1128ace812f297400087150b06160417382ed0316122423984af09560a7451e8adb051222aa048c48900d1022e045856f1369022e03f80591346022c04885611369024603f89a306ae00042c1858105be0bb40c58279034e003c01d8473070a0ecc25489ae8117000416f857d05da123c2498181135626cc1c988ad1166147c452408583e2248a03fc0850ade01fc042c37d158e02142868ad2810b160c2be8198810301143ea407f8afe15f42d782df05ce0cd2034c4c108e5017e2c1857d09b90166000841108060e9c04383a4809305d405587690f4e05c43ba402f88ba0692014c0010341009e0008b5a800f062c24480848003009c0fc800100522a1c00383528053009c0fc8029031600bc2478367153e01062868aa2806f)) (q (ReplayFast.packedGroup 6 0x28c2027c3cf089900c608b815c80131fdc0b987b880071c0400180310191000e004804f00061c1a027c04f00621a32027c31b08720f5c02d83f480670be4157833080631c04018800980121bda018c0330062013c001844100c2014c383403180d2000c018805080b72f043224053879a13ac051405188d6117427280090b5e01e2027c27b0062030a01bc4eb054900ce00480950e0100c61ec8036805f0c84032402185762f2a007c43901890026017870105de1c040018701005e030c00483c5001e10dc018802100a21b7421585ad0122066c3a340318e0200bc0618009078a111c32385df0d4a014c02d842b0b5a066c35940218e0200bc0618009078a10dc22386470bbe191433d80210d9a1b9419b8c3d0dc607ec36b402182ae0b3c1828c170e7500761828156801f1c0421b802f08d6117427080c300120f1422386470bbe03a4007804f088e191c5cc8053006202f404b400f801e0074060846b08ba138401081a90136016c36684eb0065013e2d6804e80cb0aec33e405b815a057c35d402f88d6117402d842f005e01fa02dc05b005f00bc04787010006110202dc701051600241e284370101014e35783370d8500d630481e103ca07345bb403395e62cbc1108b48804f0c942d140179826001a004c7010006002439d8701001200cc357801700420f3401340178e0205f40b98691176a1b32004c7010012032401980090e022ed417740098e020f34019802f002e023c0048064802f00cc235845d068e0d0c1ff83a509be002403285ad01110026019805b071a008422e8345002e003c1a1801d16762cfc5a18035001206940d48093058e0a3c06c8102806b036c05380350c2616c41df8afb01f22b8c0298ac480b70d1c1a183a700b60ea205ec58b051a0c1c366405f8b7a162a019c46b08ba0d140078343003a00cc27080ed070a017c00481a50396024c05e80d30a06008457b821f01e9034e0108b8b0a0e2e2202fc46b08ba138401980d301c6017a07ac02106862e0c007801d0e5a1c2c1cc8093017a2bda071c5ad01a70d0c1a280ed08d611742708033006203d45c38b81171215bc2b08b7d01c62e3202fc00f0686007461a8b8f0182017c0698af881eb11ac22e84e101e903b62b5846b08ba138401980ed01eb00c45c740ed88d611742708565050903a6372875700f61cea019c3cd0e0100be2048403006615ac2b2802e806715f4235845d09be00cc010850d0a062aea019c0210065038e131813e81a70884396404588420f7408c82fa805f00bc02240a381460a4a067cb7303b22d5a05fc31d019d01660b980590159025e04b87550ebe1b8c39b843902e6317c03d40b18b522eea01bc347068600da040c4450c8e2e64130407980622d3202dc46b08ba016c270403180621cdc26a8754804300840aa406981621b12032c46b08ba0d1c1a181a3074e0ea402dc42b09bd00de216808080530c3419a40218e02000e0108003006e025435486f30de21bdc15582f9067a0192010c03708d6119401080170652151401485a3026213e402d86f7049a1ba202dc2c5054100a621b85a7006e025438283cd066e1bb2001c021002e01a401b809500520c4c18880030042005c0978079017d000e36180030d4900a601b80950052169c02d8021002e01a615f813100d101e62d38037012a016a014c079057e1aa40148017004204bc01b8095163902fe0148b1c812b1aa40bf86f6805300a437940798042005c0988069006e01e405f818701ce025205fc021002e04c4235845d00b60bbc382804b0df213742688b7f16460cbc0a086b480b70f3421b87050836112c32785c50d521bcc02d86f6806f0c942d580370b560b6419285ab0042005c09880bf177a003c09080d308ca0a9c16686110dd21aa436286f300521074378811504a2070c0e68b0481a72ef417740bf864a1514161829f05b6086203cc68d00f2093c37b40958d521b1405f814f04b21bea03cc68d07ae1aa419285ab0dfa10d403c86c5083a024401b86f080f3008400b85ab02621a34354800f061a0864379802901a60b3404a86e900f22b82069c5ab02250326354817d0d19030e20e84170db902fe2d380b180061c12057c7ed0661028e0bf81790d4902460b9809081371d0c392807b0da9025e20d84190ea9024622386290159023e0a9842d1741022e61a831501d1022601082d902b6089a043c52b0b5a020a042c51f1621020605a83a680ff13841804077862a05b202ec30b00b901ae216816680d3094c194806a80c315f40a9842f1741017e5c2839915f1017612982bb04f1016e17f812680b318a41fa404d863e0a92017c04d174200bc4fe40518eb6000c36e402f82a600ba026c34314fe000416f82ed0042003c02c83e5009a26d40928277000228741a28a9b068629fc2328017057e15c41658ac70c22014406440598002287416f82ed08ca005c026874704ee0afc2b882cb158e1c64308805183a62912026c001143a0084007825d04ce04944da4045868e0d2456e8adf08290106194813880772f4c222403386c62ada018c4d109a61cb2017c2ef0e0100a609586fc804f13ac5a140038052009c0ac8003005e053c585402f8eb2045c35f400380521d640ff8031005e0c24214815902a216142ba846b08ba008400b800f003a0f640c2843109ba0e1c06e84d10cde) (q (ReplayFast.packedGroup 6 0x16d46224131847a211a097c3d1001e106421c803a825b1ec40bb8764824b22646198846823b04743e6412186120482091c80b01362262090c3030ff501663e5886300b2202208ec80b00b2219208cc43700f9044e275885880e705cc03940cf886e033a057c17f015d01be185806e802b0c9c00a4003864e000a084c31906362162083c41b05fe007a081c3d110e903f643e8575070e112c3238b990b26134406e8c1d0b0e0b441f783df10ed03ee3ff80a910b903e620c84170fe503de12087ba81eb066c14b812481e708f441d404d89da0132063c0c715fd01ce051862900e5031e063884c81d70f3407540f187b60f345a2408988560222077c41b083a2082076c4d1046903a617c84eb055e037a057c31b006501e608c807880d30be40344091855a007a023c41708322202021c0af016500d602382fc804b0cac18a81530afa061c2d380e9010630d42918529004a02040488bcd0086096c14b803481d30c542d3808303d6021429180810a860bf2071c11902990386430851f111103661858bd081af1e1c125884080eb0c34608406f864a16ac627402f84a601d2010c02f00de0082058c3250161034e19082c1005103461e684eb0525033e2698307079a03c205ec2c9051d02e618785a9056502be2c98c4a813713441464097862614ac08e4095864e316203cc0a100f219dc1fc85cf0145024e19382c118b1023e62b80251869000e001808e8113000c04d40858006025a015c003005502060018092808f000c02340238006022200dc003010100160118003800a09140014005800a006c37a404b8622012a03bc3d7066d019e20d8c1301410186215825e80a70c5414a4051815a18a4024402b857e00aa024c17300cd006619180188063108c01840138556077a005c00b00250086190802080570c9c04a401f815e1122001c0050e52000c12687088007001400187288037000c1248708802b0af4069400d8836113a001c1cb000a003400f818b0036000c00a80ef01720b2c09080490056014c2ab856d00a22c445868b0716262bbc24189b10a29014607182470d0e1a5c08a868a8057007c006812103162cc458a80e915e900560018005001a007c00a8121005601840288b1480c306340c5856b0e41014e2af856303f900ae07d86a302f21af200ac2cb01dd000e0068015003600ac16581fd0aca000a015c02b00a6018435382af031a062c39085710ad62ce2030c2490e45014e353817f0dfd00ae002802a80a3014404286b880a303b407b8744806b10bc03b402b8056093c124868e80571a64125872880230c1c1a54005800a0c8c375823d0ddd001600282df067200ac16680050ada0044373402b800a0b7c19a4011831a062c0298051142100160c7819100220c3c17a8405017a0012008c011006a1bac067830b061a0ccc0c6818b059a00ac2b880611649033e37580350022063c0c882f50592062c06b8153019e005400f82c3025e034406c40d7843a2772068c21d132204ec4db40cf801a007c090403580220cd417b830b061a00d439a8723019e0b64365818d0322062c2d585530e621ce414e8727063a035c21c842901ea19fc323859f0a02112a067c18d0316034201ac01109a61c0a015c01f001a04840c586c70e1e1aac38d8115006a08745834011800a2e8c0158011066609a4373846d08be06340c584df039d004600882d9059a0c2c1868060806b1b1c0b986aa805700145d18011061a0c2c0158333006a081c030c0d700c2091438d406180c205cc07986c680c309143554035800a2e8c185830d002200ac199803500c2033c06bc6cb0e6205cc35640cf831a003400f818b0242033c38d86bd0dbe065408a8b1703b22c6a067c0d702e6033c36340d78d56033e0ca818d0316033a030c30d06161b4c3a481730d6100d6166802b831a062c31c81fd006a1b9a008c011005611b422f818d039a137c59a402b831611b422f84df16590046186830b00560184006801f024200443554061861a0c2c166846d031a00340c7818b003607f416c80d70abe018405c80f9166e2cb459a8b4b04622bf413182290e7900ae186830b001a007c01587230e121b2c5cb80e10d5900ae0c6818b00560b3410440e188da117c08a84df161d00ae18682f70d8e1c74015871d085211b422f818b01c2058206bc46d00c2062c5788b3705b22cb406b855f0e46098c5a54085810a1ac207dc0fb02fe05cc36c40fb8dbe05c43a6408582361a8a008c45f08e214c438e87170e1e004404240f7822a1b6a079c46d08be137c0c586d301e61b2c0ca8b7481eb177c5cc81d503922c9a079c6e109a61b2a077c4c503f903b608b81190da503a610d80e38e461ab408a86ca81c3137c06b40d989a61b0206bc21f04362cb2069c1b51795034610580350e11032610b82e2818710d40514019859a00a2009c0190026000a060cc350382020a05ec4cd0601029e18d8062811f118415f825308c6116404740a3882e112201ec30f0079000e00180f28137000c13a4097800607a204ac003032d024e00180e08123000c07740478006011a047c00301ad022600180d08103000c23940238006008a02fc41b0872017a03fc3dd00f3108417d406985520712032c06509a61344460406591c213544644061890e137a02dc0091085014e00081e503b22802028c1e5039a) (ReplayFast.packedGroup 6 0x8f43ee40338b5200ca021c327036a0b140118212803f00f400f8043030e020c021c043005a009c04f8883086a21d40bb8869055a041c4424027803e01bc01e401f808600f4016802701ae007c03a85a7008d01d6016813a808f04cc0234027803e010c01e802d0266020c18a842f004e169c441807501762c840b888748107010c099803d005a04f42d38883008f01d458e401f808600f40168133003e05fc441888510ea01d4271883d09a616ac591401f808604cc01e802d1106217c03a804710ea05dc0b8801e80eb04ac434401f886a0be411f801e808f16ac58e4043805a020c04f804700ea00f40c38042810700f4023807506220862023c075005a011c0bf887501a6059a023c02d008e05e443a4047808e00f403a8043004e035c1e683f50c8e18b421780b90a3a00b442f822d110101d6016813d00ea00f404b802d100200b420e888300ca191c2ef8162807b00b4443802d0872020c04780a702fe23a4471803d07ba239a053c02d014e018c47180d1082e2392031c439063a14e401e83f700c5029e474824911ad023e0168083011e027e0bf8874811f020c01688750636023c02380a7054a14cc276884f049a0054417408f805a217c21c80e8810700b40478883087200b4041408f83f600b4021817f011e21d204ecba5000d023e021802d087204f4441813f010721a4036812b0a721a042df8b9d1101010e11f8043005a019444286471732001c41e407584d600b4021880100ca22143238b990ba620f2021c02d110500f6036812b016500be15f802e80670c940b7802680630c345e8402d806205fc097803d006200b40bf841900ea0194323862d1732010c2178315030e169c5dc80830a3a03042638bcd00660c5c42d822d10d500ce019814a8087010c03dc249108901d6124884080cb10d42244041849220d2016c03d006201042d3817f00590106018817f0832010403284350892191c5cc815080cb05fc40c807510490106018803d011e05fc20c80490c8e177c11d864f0b8a049c03d8b99078e09040328161024a01040da811d049a228a047c17f0832046432385df173201ec07688da805b0f441268b4507b60dfc1b8837d06ce036c5728b3d168e2d040168c7e808710640764031806205f41e9803d0086036c03ec3db0b4e2d12021c03101b6010c06b843507a605f420c80fc808705f406d803d07a616ac0724031806201f4073808f175a027c43c8435107610641e684d50085023e018807d10f210d4081814280fb00f4037803d011e01f42d4802701e901f601e807d086a023c271809d078e0c3421a84d709aa16ac5f4813310e204ac591409d88322114091883681330f44609408f8162037203ec78700de21040c784d507a2009c4488c330cea19dc31785cf0832111409a83f9013e0594086888901c20fa2018c03d013200c40c3807d0832023c43c409980fa106443c84350892191c5cc8098811f10d40c0407d822e00c203ac437002100c620c803d006201d403e84350892191c316808f0b4e020c28e8182811f01f40188075011d02660a3887c811f10d41e6814280fb00c443c807580ea00f2013c30d064a054c2bf85a9186a05a45d68be30132023c610809d004e0bd414882d680b316ac5e84031883200c407d8878806300f402c807d0062106421a84490c92177432385df0282043c3fd88030256038a0a0c30f043100c620c84350892191c31685df0c8a01ec01880a91185016602c807c80cb05040548065051901f621b807c82a31fdc619880882470f44609820c81bb05cc20c818f101210d41e88c1301b9045e037803c80fb106403e86470bbe062a087c7fd0152216a02cc419086a11243238b9907a2037402c403182a20f740ab8031022e043a07dc4350892191c2ef80fa82130424019403d807a048c098c249108d04be30285cf0231049607688be8247057401e411d973203b2087c3e705a6043a059c53907e500f608e8123007a317420c83d1088a191c2c988d309aa135c059825511d900f620c82e507a211143238b99025e0c8c01e8124825f04c442c4123825e10e420c83d1024621e2097c11d031a10e420c83d1025e1114322867b001e01b442583231072135c01e8870825f04bc429801910820914418418d823a04fe1868c0e8247111432286470cf61894090c577070e13ac2cd8c1707820fac16a83ee823b0484449813f10fe0b9420c84490c8e2e6408e8133024621cc09585ad163904761e885e30239048617284190242039c0c0c7ff079a112c32385df00f620ea090c57705ca10640c683c7088a191433d86250b36305c27583870301037609080dc831b063c1728419031a1124322867b187a21b20c7c1731009063620c82e50892191c2ef85e3031720140548860830b31945fc816883072174116887683030f0416a83eb08ad05e6124883c82e30abc0b84177862e21a20bac1db015905c615688de82db2e64003416b8b5a066a0b3c82f048a20f20b1c8010152217a071c2ab01c505864668437067d057620c817f01a1056e3e0815584921ee207ac42f175a319407a8168829f00641228104829b0c9c5f6414b849220da0a4c01502c5051e619883a828b09243fb414390fa135c41d4141815201ec464413f82e6202a09ec7c302e6200209dc78302fa1f0a09cc77b02fa1eea09ac4190b9e)))) (q (q (ReplayFast.packedGroup 6 0x8c5da8003001a009c040801d00c9009e011800310c5008e2d5800b001e2ed401180090f6609140374023808e008c20d8027089e002c0078bb5009703943234027883605d2011c00b001e2ed40438808801b1ef40b987fa8017000c005800d079a009c01280910045009e0018027009605f43be404b800601260258836804f000c3de400b8016003413e814f01b5008600c8105002b09143dc400b802a009c010800b061a016400640078c8e2e6400387788017005406b843700a2002a00ac047002a00940064015802a16a40788021806a003200ac7cb0f561d8c05287b8801b02c40338027005a00545da800d0ff6218c4308049003b0074323400d80ce009c00a8bb5004220140448067015a177c3238173001902260108067004e00545da8825010f10740b981748043021c20d802100ce009c00a8bb50c8e2e6402880c0810f019c0288027002a2ed4404401581ae10d4043841b00c20054121883480c301843bc40878f160216125884480cf16ac1928047177a019a036cbb5001d019e004823d013e1eea00dc06904821fa43f280550035018e0bf887c8067315c007401b849a1f62007c01f00c6006c042830d0f861f1c21a800f17a20f4422286450cf604fc3df806d0b561f32007c01f0f8e10d43e287c300c6021c3dd83d100ce11143e58645006619ec00787cc810b006c00f80630f861f1c3d5843507a2021422287cb0c8a191c058867b0c4a04843e64087805a1ef2042c41d012901f6120804080ef09043fc406f85d220ca031c0f90f9100b612e802c80c308f43bd405d987a21c2029c11b00fd013621a88788097033c431403f800e19dc2e7841b004100ee2778112805f001c44c402b91d6033c4674023806a01f2010c437186100760b68836802f1e6c06787a8802b0f5c00b40038002000c20b8419003a005402587c502fa1e1200ac001002a015a00ec01f0fe5000e000801502f6007400f825d005a005400087b90f8e1f0c02b83d1086a111426b86450f9619ec0018187016500760008099002b097405e802c80231dfc0be87be80171fdc40480770ed50016124824f0ef100060308001019210d400f87c30f9600443dc400180c2011c00e80010802043403080b90622054c12e804d000a10dc04486470c5a2e6400380f5108220ec01f8b9f049a20e428e8829064e094c15f8015032609dc0cf8022800b00bc000c061008e007405b806104ba0134002841b01d2019432286470cf618c45cc8007000203cc036803b108d000621a832305920c440a982530326000407a4005976a02dc12e804d0f160f5c448843507ea191431880050076014a002c89106460b24188815304a6064c446800180560174000800b004208540028533025206fa00ec061008e007421b8061019600bc04288410fee0cb441f402f80c22114124887c803b01840378047061601840658063003a21043fb8845005e019200ec2e50196021400e889880c7018406582e500a60214420883900c6211a042c5bd000d014e0718890803b014c00e830709a6017a029c5df0ba2191c33c80a3000e2232001c52b00a6054c189832704a60afc13b8193091e000a030c25d009a06cc030801b803e056a001c003057e094c295831300360402030c42b010e097402683130a56018426c8085012e062404d8249108e023c41f409b90ce21fc01bc877063a105c01b408981460194444408788b2116c044404781ba1ee2000c253029a000413b403b8b560362016c0e700820134023802d007601bc3e682c9023e19fc3418b990b9e021c3d580bb0f86026c60f87ca8177025c05d4087886a021c5da80b90c661f0a01dc06f005a1f3413e8763010e02e421a83d70076047a023c02d008d01ce11e87b8805b00b403980c300de05cc405811f0cfe03965cc80c0818700b4037803d02fa2ed4072402d82fe05ec04c802d10e902ce3df806d0f99013602080e70166013403787c50186191433d811f0f99033620d841d0f690136059804101ce013407d801f012e033207dc30b0431013600f80b30082039c04b806f01c6106c026806481c721c40318898819b02e403280cd009b01343238b9901c50076404888d003a211207ac007107d03ce003883881db063c3e340e781ce0102074cbb501ad039e11e884081cb08f43bc40e3800e211a070c7cb02e6202206ec0cf0f95036e3dc817d0ef1034e3e5817d0f15033602688988197106c20e88088193007c3e340b38082090405940c18fee001c40440bb8f561ee42e987ca8173106c20b888c816703cc02040a7879a0cdc41d404180822122039c097003d010602087bb004e01cc09c804b013d01ce0378859004e025c42b80a70ff210e40398850814f10e404b8857176a1dec03b8834805f00bc32340418082213204fc1730ff102660258056812b026404d4091825a05cc0be8770811f105c068408d883a076a040c41b083a207201fc435062e0bfc20d80908073139c01f803901fd01560da8327058a15141328055054202540f980810196033408584c3000a02341074043980a198407f401b8086006a041c843011e30e40414097885605aa047c07510f5021615f852b04a6008c0a440358656169c0f58035010a0b6c04780810192006a047c5a70a46101a01ac46109ea00d2044c4db0111020e11e885480eb092442140478482) (ReplayFast.packedGroup 5 0x2c00e801b10c60c2402f84d3106d006e005801d0036001c20e83cd09d602fc0fd885a8037002c003801b083a034442e401d8016006a003c00b000e1fea005c00b083a007421c84490c8e177c0af80ad0f89002e00e8439000e009c0058c390045009e065804b0891008e00381450ffd007600e841d02ea005a00ec007000a202a003c007003a01b40114007800e00040a5401d803a0004003824b106d007600380010ef9006e0028864800f001c00d801d000a04c4003401d835602ba003c01d000e106c21c84490c8e2e6400d807901e9001e003801d07ae0fd4322867b004e0174011830d186e002a013c007010a07ec0114007804601b400e80270872106c0038448804f008c186806d001630dc3c540238046007421c80a68047008c43e8001044e061412b800b00e220ec122882c8047007401b8866803b007c036801d01ae106c2c2800500ca191c5cc802f000a211a00ec01d003e0f3c0028899000a006c01e85ad0115007e002887e803b001400d803d001e01b405a8bad11d9006e023801b049e0c540058c370f81006e00e801b003e106c12487e0803f00740688016803b1d8c03687c0803700cc3b1400f800a1e32005c0050016010442c87bb0872003c3fc841d0039003e002800b10b210e400787bb008201b442682f9055e037c002803a8017006c0058110803b3184056401b800a10dc447800f005a001443287cd082e028c323864f0bbe17140548109101601b443f400f801e006c12588348037090c0074017800a1f32007c00505c21dec3c680c5001703ac3414005801e000c002800b02fe1ef2007c003001e0014024400f802e003c00b80350016001400f87db048e1d92005c00500162172007c035001d005e002807d000a002c000885c800b007400580570036001404680ac800b009c00280170046106c00e844f0c9e1714034824d0ffa01543fa40238036007c00b8035003a202200bc027003a01da002c0050016006c00e80ab003e008c01a80ef004e02b42ef8647009e005a013c00b003a1ffa00dc01d0016015c0138051001e013400d803501ed006e00e80cd0f3e006a028c0270f96002c2d380f1006a08e2026c00b0f81008e0058238803b0074011802b82fe0552011c023005601e4067883e8057008c013c585008d008e00e807b0066001400ec01d001e002c019802300d60434012887900fe21da012c0630fdd008e005801d006609fc02684490c8e2e6443e80a110ed0076005817b0016007413f802b002e013c3238b99014221f200ec00b004a03542d380c70f01002e05880030016003c5da8023001a009c00e8003019e231200ec00b001e)) (q (ReplayFast.packedGroup 4 0x2fc200ac2c3002a024c00bc017048a004a00ac3270052178c5f782db061e0a7414f81b5045e010c01c80190036005400e8245004500761588b271612065408a87f68037091402d401980de006c00e8021003204dc00f40018002020a012c00110dd008e00088c6804300043eb401f800222a200ec0011141006e00088b8803300044094017800220ca009c001108500460008074801f0004403400d800207b2005c001112d00260008894800f000442a400580021e22001c87b000300040158001000a056407680050002001c0b980030f7a014c3e24007800a0564003800100ae30e40704007800a00040b9815900ae038400487ba800b000400380050016000c006400b800203b43d5804510050016002800b003201b40008105001e05f41228778801f00040368020801720ec01f8006800b00140368001001605f4030400b80e61eea002c84d003e001462e8007107602740624007800e00040be824b0f71001e003800100160384003800b001e30e400087f900130844004823700dd003e003800b00ae0002005c0010016003c03680d2801f002c01280008017002c01987870066000c0fd80010efa1d8c009801080170004019817a800f001c000817d002d001e002800f000e003c000800500660baa003c8ed00da209a000c001000e) (q (ReplayFast.packedGroup 1 0x340028015059a30ec0098019001e00040048025187e002a00cc01b000e0c8c014856f0061001e00c8006803700440014019847a004a00ac0150586) (ReplayFast.packedGroup 0 0x440018017000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20095 : (runProg 6 (evenMask 217) (s20095,get4 s20095 0) p20095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h56 h64 h79 h80 h86 h100 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5064 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z6352,Z1029,Z1029⟩,(R u109 Z2315 109),Z3613⟩,⟨⟨(R Z165 u36 36),(R (R (R Z5278 u15 15) u79 79) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1360,Z6570,Z1360,Z1360⟩,(R u49 Z2530 49),Z3883⟩,⟨⟨(R Z402 u88 88),Z5954,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1506 29),Z7087,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u56 Z2843 56),(R (R (R Z4236 u15 15) u79 79) u112 112)⟩,⟨⟨Z797,Z6138,Z797,Z797⟩,⟨(R u100 Z1863 100),Z7743,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4773 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5146,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6408,Z1114,Z1114⟩,(R u45 Z2335 45),Z3675⟩,⟨⟨Z255,(R (R Z5322 u86 86) u112 112),Z255,Z255⟩,⟨Z1410,Z6610,Z1410,Z1410⟩,(R u49 Z2588 49),Z4048⟩,⟨⟨(R Z506 u76 76),Z6010,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1580 93),(R Z7352 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2970 u60 60),(R Z4316 u86 86)⟩,⟨⟨(R Z930 u86 86),Z6202,(R Z930 u86 86),(R Z930 u86 86)⟩,Z1966,Z3242,Z4817⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5216 u15 15) u79 79) u86 86) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6444,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u112 112),Z3741⟩,⟨⟨(R Z298 u86 86),(R Z5434 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1444,Z6666,Z1444,Z1444⟩,(R u124 (R u100 Z2662 100) 124),(R Z4114 u76 76)⟩,⟨⟨Z571,Z6052,Z571,Z571⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7460 u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z3029 124),Z4388⟩,⟨⟨Z980,Z6254,Z980,Z980⟩,(R u39 Z1998 39),Z3335,(R (R (R Z4926 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5241 u15 15) u79 79) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,Z6534,Z1321,Z1321⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨Z357,Z5623,Z357,Z357⟩,⟨(R u93 Z1489 93),(R Z6778 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2783 u86 86) u120 120),Z4182⟩,⟨⟨Z695,Z6092,Z695,Z695⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7531,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u124 (R u108 Z3090 108) 124),(R Z4733 u76 76)⟩,⟨⟨(R u24 Z1000 24),(R Z6300 u80 80),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2145,Z3454,(R (R Z4964 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5071 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u88 88),Z6368,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨(R u100 Z174 100),(R (R (R (R Z5292 u15 15) u79 79) u106 106) u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1369,Z6582,Z1369,Z1369⟩,(R u113 Z2552 113),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z5970 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1510 29),(R Z7191 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u56 (R u24 Z2850 24) 56),(R Z4254 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6152,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7803,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R Z3181 u64 64),(R (R (R Z4779 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5193 u15 15) u79 79) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1154 24),Z6416,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u45 Z2339 45),Z3684⟩,⟨⟨Z265,(R Z5347 u112 112),Z265,Z265⟩,⟨Z1414,Z6618,Z1414,Z1414⟩,(R u113 Z2602 113),(R (R (R Z4056 u15 15) u76 76) u79 79)⟩,⟨⟨Z512,Z6018,Z512,Z512⟩,⟨(R u93 Z1592 93),(R Z7403 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 Z2983 124),(R Z4326 u86 86)⟩,⟨⟨(R Z934 u86 86),Z6214,(R Z934 u86 86),(R Z934 u86 86)⟩,Z1973,Z3294,Z4857⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5222 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6496,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R (R Z2458 u44 44) u64 64),Z3760⟩,⟨⟨(R Z321 u15 15),(R Z5441 u86 86),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u124 Z1452 124),Z6674,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2714 113),Z4128⟩,⟨⟨Z579,Z6064,Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7479 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3038,(R Z4450 u112 112)⟩,⟨⟨Z988,Z6262,Z988,Z988⟩,(R u56 (R u39 Z2033 39) 56),Z3352,(R (R (R (R Z4932 u15 15) u76 76) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5249 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1328,Z6546,Z1328,Z1328⟩,(R u113 Z2515 113),Z3861⟩,⟨⟨(R u24 Z363 24),(R Z5719 u107 107),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1493 93),Z6801,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2787,(R (R Z4192 u15 15) u79 79)⟩,⟨⟨(R Z720 u80 80),Z6102,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u100 Z1850 100),Z7542,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u124 (R u108 Z3094 108) 124),(R (R Z4746 u76 76) u112 112)⟩,⟨⟨Z1004,(R Z6312 u80 80),Z1004,Z1004⟩,(R Z2159 u44 44),Z3488,(R Z5000 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5081 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),Z6380,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R u100 Z183 100),(R (R (R Z5301 u15 15) u79 79) u107 107),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1390,Z6590,Z1390,Z1390⟩,(R u113 Z2556 113),(R Z3992 u86 86)⟩,⟨⟨Z466,Z5986,Z466,Z466⟩,⟨(R u93 Z1532 93),(R Z7199 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u56 (R u24 Z2859 24) 56),Z4272⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6178,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1934,Z7835,Z1934,Z1934⟩,Z3206,Z4785⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5202 u15 15) u79 79) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),Z6428,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R Z2381 u106 106) u112 112),Z3716⟩,⟨⟨Z275,(R Z5385 u112 112),Z275,Z275⟩,⟨Z1427,(R Z6626 u64 64),Z1427,Z1427⟩,(R u113 Z2612 113),(R Z4070 u76 76)⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z6030,(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨(R Z1629 u64 64),(R (R Z7410 u64 64) u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2997 u106 106),(R (R Z4350 u86 86) u112 112)⟩,⟨⟨Z959,Z6222,Z959,Z959⟩,(R u39 Z1982 39),Z3317,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z6504,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2490 49),Z3765⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z5459 u86 86) u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u29 Z1471 29),Z6682,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u56 Z2748 56),Z4136⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6072,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1736 u36 36),Z7493,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u124 (R u108 Z3081 108) 124),(R Z4602 u112 112)⟩,⟨⟨Z992,Z6274,Z992,Z992⟩,(R u56 Z2044 56),Z3359,(R Z4943 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5256 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z6554,Z1349,Z1349⟩,(R u113 Z2519 113),Z3874⟩,⟨⟨(R u24 Z367 24),Z5886,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u93 Z1497 93),(R Z6941 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u39 Z2807 39),(R (R Z4204 u15 15) u79 79)⟩,⟨⟨Z789,Z6114,Z789,Z789⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7553,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u124 (R u108 Z3098 108) 124),Z4755⟩,⟨⟨(R u24 Z1008 24),(R Z6326 u80 80),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2209,Z3496,(R Z5011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5096 u86 86) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u86 86),Z6394,(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R u45 Z2331 45),Z3647⟩,⟨⟨Z218,(R (R Z5312 u15 15) u79 79),Z218,Z218⟩,⟨Z1406,(R Z6598 u64 64),Z1406,Z1406⟩,(R u49 Z2577 49),Z4006⟩,⟨⟨Z475,Z5998,Z475,Z475⟩,⟨(R u29 Z1555 29),Z7207,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2934 113),(R Z4288 u106 106)⟩,⟨⟨Z906,Z6194,Z906,Z906⟩,Z1943,Z3211,(R Z4801 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5210 u15 15) u79 79) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z6436,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2385 45),Z3735⟩,⟨⟨(R Z294 u86 86),(R Z5410 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1439 u60 60),Z6658,(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u113 Z2616 113),(R (R Z4094 u76 76) u106 106)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z6040,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7443 u64 64) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z3018,(R Z4366 u86 86)⟩,⟨⟨Z969,Z6242,Z969,Z969⟩,(R u39 Z1990 39),Z3326,(R (R (R (R Z4922 u15 15) u76 76) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5234 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z6518,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2506 113),Z3797⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5479 u86 86),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1484 93),(R Z6698 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2768,Z4146⟩,⟨⟨Z671,Z6084,Z671,Z671⟩,⟨(R u39 Z1783 39),Z7514,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u124 (R u108 Z3086 108) 124),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨(R u24 Z996 24),Z6286,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u100 Z2069 100),Z3375,(R Z4950 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5262 u15 15) u79 79) u107 107),Z158,Z158⟩,⟨Z1356,Z6562,Z1356,Z1356⟩,(R u49 Z2525 49),Z3879⟩,⟨⟨Z380,Z5935,Z380,Z380⟩,⟨(R u29 Z1501 29),(R Z7015 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z793,Z6128,Z793,Z793⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7583,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u45 (R u29 Z3124 29) 45),(R (R (R Z4769 u15 15) u79 79) u86 86)⟩,⟨⟨Z1019,(R Z6334 u80 80),Z1019,Z1019⟩,(R u45 Z2302 45),Z3566,(R (R Z5059 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,Z6358,Z1030,Z1030⟩,(R u109 Z2316 109),Z3614⟩,⟨⟨(R Z166 u36 36),(R (R (R Z5279 u15 15) u79 79) u107 107),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1364,Z6572,Z1364,Z1364⟩,(R u49 Z2531 49),Z3885⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5958,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1507 29),Z7089,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u56 (R u24 Z2844 24) 56),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R Z802 u15 15),Z6146,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7744,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4775 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5163,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z6410,Z1148,Z1148⟩,(R u45 Z2336 45),Z3677⟩,⟨⟨Z256,(R Z5325 u86 86),Z256,Z256⟩,⟨Z1411,Z6612,Z1411,Z1411⟩,(R u49 Z2589 49),(R Z4050 u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6012,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1581 93),(R Z7391 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 Z2973 124),(R Z4318 u86 86)⟩,⟨⟨(R Z931 u86 86),Z6204,(R Z931 u86 86),(R Z931 u86 86)⟩,Z1969,Z3259,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5217 u15 15) u79 79) u86 86) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z6446 u64 64),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,Z2450,Z3756⟩,⟨⟨(R Z299 u86 86),(R (R Z5436 u86 86) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u124 Z1446 124),Z6668,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u124 Z2669 124),(R Z4116 u76 76)⟩,⟨⟨Z573,Z6058,Z573,Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7464 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z3030 124),Z4436⟩,⟨⟨Z984,Z6256,Z984,Z984⟩,(R u39 Z2001 39),Z3337,(R (R (R Z4928 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5245 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,Z6536,Z1322,Z1322⟩,(R u113 Z2512 113),Z3848⟩,⟨⟨(R u24 Z359 24),Z5654,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1490 93),(R Z6785 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2784 u86 86) u120 120),Z4184⟩,⟨⟨Z715,Z6094,Z715,Z715⟩,⟨(R u100 Z1847 100),Z7533,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u124 Z3091 124),(R (R (R Z4734 u15 15) u76 76) u79 79)⟩,⟨⟨(R u24 Z1001 24),(R Z6306 u80 80),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2146,Z3456,(R Z4968 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5072 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u88 88),Z6369,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2321 109),Z3632⟩,⟨⟨(R u100 Z177 100),(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1374,Z6584,Z1374,Z1374⟩,(R u113 Z2553 113),Z3978⟩,⟨⟨(R u65 Z446 65),Z5974,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),(R Z7194 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u56 Z2852 56),(R Z4256 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6154,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1905 109),Z7808,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3182 u64 64),(R (R Z4782 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5194 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1155 24),Z6418,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2363 109),Z3688⟩,⟨⟨Z267,Z5354,Z267,Z267⟩,⟨Z1416,Z6620,Z1416,Z1416⟩,(R u113 Z2603 113),(R Z4058 u76 76)⟩,⟨⟨Z522,Z6022,Z522,Z522⟩,⟨(R u93 Z1594 93),(R Z7405 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 Z2985 124),(R Z4334 u86 86)⟩,⟨⟨Z936,Z6216,Z936,Z936⟩,Z1974,(R u124 Z3297 124),(R (R (R Z4904 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨Z88,(R (R Z5223 u15 15) u79 79),Z88,Z88⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6498,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R Z2459 u64 64),Z3762⟩,⟨⟨Z329,(R Z5443 u86 86),Z329,Z329⟩,⟨(R u124 Z1454 124),Z6676,(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2731,(R Z4130 u86 86)⟩,⟨⟨Z582,Z6066,Z582,Z582⟩,⟨Z1712,(R Z7480 u80 80),Z1712,Z1712⟩,(R Z3051 u107 107),(R Z4452 u112 112)⟩,⟨⟨Z989,Z6264,Z989,Z989⟩,(R u39 Z2034 39),Z3353,(R (R (R Z4935 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z6548,Z1343,Z1343⟩,(R u113 Z2516 113),Z3866⟩,⟨⟨Z364,(R Z5736 u106 106),Z364,Z364⟩,⟨(R u93 Z1494 93),Z6813,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u56 (R u39 Z2795 39) 56),(R (R (R Z4194 u15 15) u79 79) u86 86)⟩,⟨⟨(R Z721 u80 80),Z6104,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7543,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u124 (R u108 Z3095 108) 124),(R (R Z4751 u15 15) u79 79)⟩,⟨⟨Z1005,(R Z6314 u80 80),Z1005,Z1005⟩,Z2203,Z3489,(R (R Z5006 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5083 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1062 29),Z6382,(R u29 Z1062 29),(R u29 Z1062 29)⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨(R u100 Z186 100),(R (R (R Z5302 u15 15) u79 79) u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1393,Z6592,Z1393,Z1393⟩,(R u113 Z2557 113),Z3994⟩,⟨⟨Z469,Z5990,Z469,Z469⟩,⟨(R u93 Z1533 93),(R Z7200 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2895 49),Z4277⟩,⟨⟨Z883,Z6182,Z883,Z883⟩,⟨Z1936,Z7844,Z1936,Z1936⟩,Z3207,Z4790⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5203 u15 15) u79 79) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),Z6430,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2382,Z3719⟩,⟨⟨Z286,Z5388,Z286,Z286⟩,⟨(R Z1435 u60 60),(R Z6628 u64 64),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u113 Z2613 113),(R Z4072 u76 76)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z6032,(R (R (R Z561 u76 76) u79 79) u107 107),(R (R (R Z561 u76 76) u79 79) u107 107)⟩,⟨Z1645,(R Z7417 u80 80),Z1645,Z1645⟩,Z2999,(R (R Z4352 u86 86) u112 112)⟩,⟨⟨Z960,Z6224,Z960,Z960⟩,(R u39 Z1983 39),Z3318,(R (R Z4916 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5229 u15 15) u79 79) u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z6510,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2494 49),Z3767⟩,⟨⟨(R Z349 u103 103),(R Z5463 u86 86),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1472 29),(R Z6688 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u56 Z2749 56),Z4138⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6078,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u100 Z1751 100),Z7495,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u124 Z3083 124),(R Z4604 u112 112)⟩,⟨⟨Z993,Z6278,Z993,Z993⟩,Z2045,Z3368,(R (R Z4945 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5257 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z6556,Z1353,Z1353⟩,(R u113 Z2521 113),Z3875⟩,⟨⟨(R u24 Z369 24),(R Z5894 u80 80),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1498 93),(R Z6942 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2828,(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z790,Z6118,Z790,Z790⟩,⟨(R u100 Z1856 100),(R Z7556 u64 64),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z3105,Z4757⟩,⟨⟨Z1009,(R Z6328 u80 80),Z1009,Z1009⟩,(R Z2212 u44 44),Z3498,(R (R Z5022 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5100 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1107 24),(R Z6398 u64 64),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u45 Z2332 45),Z3649⟩,⟨⟨(R u65 Z221 65),(R Z5314 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,(R Z6600 u64 64),Z1407,Z1407⟩,(R u49 Z2578 49),Z4014⟩,⟨⟨Z478,Z6000,Z478,Z478⟩,⟨(R u29 Z1557 29),Z7209,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2942,(R Z4294 u112 112)⟩,⟨⟨Z907,Z6196,Z907,Z907⟩,Z1945,(R Z3232 u64 64),(R Z4802 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5211 u15 15) u79 79) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1204 24),Z6438,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u45 (R u39 Z2393 39) 45),Z3737⟩,⟨⟨Z295,(R Z5418 u86 86),Z295,Z295⟩,⟨Z1440,Z6660,Z1440,Z1440⟩,(R u113 Z2617 113),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z566,(R Z6042 u80 80),Z566,Z566⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7445 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z3022 u60 60),(R Z4368 u86 86)⟩,⟨⟨Z971,Z6244,Z971,Z971⟩,(R u39 Z1994 39),Z3328,(R (R (R Z4923 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5235 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,Z6520,Z1304,Z1304⟩,(R u113 Z2507 113),Z3799⟩,⟨⟨Z353,(R (R Z5497 u86 86) u107 107),Z353,Z353⟩,⟨(R u93 Z1485 93),Z6704,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2777,(R Z4162 u106 106)⟩,⟨⟨Z682,Z6086,Z682,Z682⟩,⟨(R Z1789 u36 36),Z7516,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u124 Z3087 124),(R Z4668 u106 106)⟩,⟨⟨Z997,Z6288,Z997,Z997⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3382,(R (R Z4953 u76 76) u86 86)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5263 u15 15) u79 79) u112 112),Z162,Z162⟩,⟨Z1357,Z6564,Z1357,Z1357⟩,(R u49 Z2526 49),Z3880⟩,⟨⟨Z383,Z5939,Z383,Z383⟩,⟨(R u29 Z1502 29),(R Z7074 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z4228 u15 15) u79 79) u106 106)⟩,⟨⟨Z794,Z6130,Z794,Z794⟩,⟨(R u100 Z1860 100),Z7599,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u45 (R u29 Z3125 29) 45),(R (R Z4770 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z6336 u80 80),Z1023,Z1023⟩,(R u45 Z2303 45),Z3575,(R (R Z5060 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5067 u15 15) u79 79) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,Z6362,Z1031,Z1031⟩,(R u109 Z2317 109),Z3618⟩,⟨⟨(R Z167 u36 36),(R (R Z5283 u15 15) u79 79),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1367,Z6578,Z1367,Z1367⟩,(R u49 Z2532 49),Z3886⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5962,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1508 29),Z7175,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u56 Z2846 56),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6148,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1867 100),(R Z7747 u64 64),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3158,(R (R (R Z4777 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z5181 u107 107),Z35,Z35⟩,⟨(R u24 Z1149 24),Z6412,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u45 Z2337 45),Z3680⟩,⟨⟨Z261,Z5343,Z261,Z261⟩,⟨Z1412,Z6614,Z1412,Z1412⟩,(R u49 Z2590 49),(R Z4052 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6014,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1583 93),(R Z7398 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z2976 124),(R Z4320 u86 86)⟩,⟨⟨(R Z932 u86 86),Z6210,(R Z932 u86 86),(R Z932 u86 86)⟩,Z1971,Z3260,Z4840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5220 u15 15) u79 79) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z6448 u64 64),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨⟨Z300,(R (R Z5437 u86 86) u107 107),Z300,Z300⟩,⟨(R u124 Z1448 124),(R Z6670 u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u124 (R u100 Z2674 100) 124),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨Z576,Z6060,Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7467 u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z3032 124),(R Z4442 u106 106)⟩,⟨⟨Z985,Z6258,Z985,Z985⟩,Z2030,Z3339,(R (R (R (R Z4930 u15 15) u76 76) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5246 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,Z6538,Z1323,Z1323⟩,(R u113 Z2513 113),Z3854⟩,⟨⟨Z360,(R Z5673 u106 106),Z360,Z360⟩,⟨(R u93 Z1491 93),(R (R Z6792 u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2785 u86 86),Z4188⟩,⟨⟨(R Z718 u80 80),(R Z6098 u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u100 Z1848 100),Z7540,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u124 (R u108 Z3092 108) 124),(R Z4738 u76 76)⟩,⟨⟨(R u24 Z1002 24),(R Z6308 u80 80),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2156,Z3458,(R Z4977 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5073 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),Z6371,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2323 109),Z3633⟩,⟨⟨Z179,(R (R (R Z5296 u15 15) u79 79) u106 106),Z179,Z179⟩,⟨Z1380,Z6586,Z1380,Z1380⟩,(R u113 Z2554 113),(R (R Z3984 u15 15) u79 79)⟩,⟨⟨Z459,Z5978,Z459,Z459⟩,⟨(R u93 Z1529 93),(R Z7196 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u56 (R u24 Z2853 24) 56),Z4258⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6156,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,Z7809,Z1924,Z1924⟩,Z3195,(R (R Z4783 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5197 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1158 24),Z6420,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2364 109),Z3708⟩,⟨⟨Z268,(R Z5383 u106 106),Z268,Z268⟩,⟨Z1419,Z6622,Z1419,Z1419⟩,(R u113 Z2604 113),(R (R Z4062 u76 76) u86 86)⟩,⟨⟨Z528,(R Z6026 u64 64),Z528,Z528⟩,⟨(R u24 Z1620 24),(R Z7406 u80 80),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u124 Z2987 124),(R Z4336 u86 86)⟩,⟨⟨Z957,Z6218,Z957,Z957⟩,Z1975,(R u124 Z3303 124),(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5224 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6500,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R (R Z2460 u44 44) u64 64),Z3763⟩,⟨⟨Z332,(R Z5452 u86 86),Z332,Z332⟩,⟨(R u124 Z1457 124),Z6678,(R u124 Z1457 124),(R u124 Z1457 124)⟩,Z2734,(R Z4132 u86 86)⟩,⟨⟨(R Z588 u44 44),Z6068,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1734 u36 36),(R (R Z7482 u64 64) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u124 Z3079 124),(R Z4534 u112 112)⟩,⟨⟨(R u24 Z990 24),Z6270,(R u24 Z990 24),(R u24 Z990 24)⟩,(R u56 (R u39 Z2038 39) 56),Z3355,(R (R (R Z4936 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5252 u15 15) u79 79) u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z6550,Z1347,Z1347⟩,(R u113 Z2517 113),Z3868⟩,⟨⟨(R u24 Z365 24),Z5752,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1495 93),Z6834,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u56 Z2796 56),(R (R (R Z4196 u15 15) u79 79) u86 86)⟩,⟨⟨Z722,Z6106,Z722,Z722⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7544,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u124 Z3096 124),Z4752⟩,⟨⟨(R u24 Z1006 24),(R Z6316 u80 80),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2204,Z3491,(R (R Z5007 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5089 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z6386,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2328 109),Z3642⟩,⟨⟨(R Z188 u76 76),(R (R (R Z5305 u15 15) u79 79) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1394,Z6594,Z1394,Z1394⟩,(R u113 Z2558 113),Z3996⟩,⟨⟨Z471,Z5994,Z471,Z471⟩,⟨(R u93 Z1536 93),(R (R Z7201 u64 64) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2921 113),Z4280⟩,⟨⟨Z894,Z6184,Z894,Z894⟩,⟨Z1937,(R Z7848 u64 64),Z1937,Z1937⟩,Z3208,(R Z4799 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5208 u15 15) u79 79) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),Z6432,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2383 45),Z3722⟩,⟨⟨Z288,Z5389,Z288,Z288⟩,⟨(R Z1437 u60 60),Z6654,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2614 113),(R Z4080 u76 76)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6034,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7418 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z3012,(R Z4362 u86 86)⟩,⟨⟨Z967,(R Z6232 u64 64),Z967,Z967⟩,(R u39 Z1984 39),Z3319,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z6512,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2496 49),Z3793⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5474 u86 86) u106 106),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u29 Z1475 29),Z6690,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u56 Z2750 56),Z4140⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6080,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1763 u106 106),Z7496,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u124 (R u108 Z3084 108) 124),Z4616⟩,⟨⟨(R u24 Z994 24),Z6280,(R u24 Z994 24),(R u24 Z994 24)⟩,(R u56 Z2046 56),Z3370,(R (R Z4946 u76 76) u107 107)⟩⟩,⟨⟨⟨Z139,(R (R Z5259 u15 15) u79 79),Z139,Z139⟩,⟨Z1354,Z6558,Z1354,Z1354⟩,(R u49 Z2523 49),Z3876⟩,⟨⟨(R u24 Z370 24),Z5899,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u93 Z1499 93),(R (R Z6945 u64 64) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2831,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z791,Z6120,Z791,Z791⟩,⟨(R u100 Z1857 100),(R Z7560 u64 64),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4763 u112 112)⟩,⟨⟨Z1017,(R Z6330 u80 80),Z1017,Z1017⟩,(R u45 Z2297 45),Z3500,(R (R Z5057 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5125,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1108 24),(R Z6400 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2333 45),Z3671⟩,⟨⟨(R u65 Z226 65),(R Z5318 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,Z6606,Z1408,Z1408⟩,(R u49 Z2579 49),(R Z4024 u106 106)⟩,⟨⟨Z491,Z6006,Z491,Z491⟩,⟨(R u29 Z1566 29),(R (R Z7306 u64 64) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2946,Z4306⟩,⟨⟨Z923,Z6198,Z923,Z923⟩,Z1948,(R Z3234 u64 64),(R Z4804 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5213 u15 15) u79 79) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6440,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R u45 Z2394 45),Z3738⟩,⟨⟨(R Z296 u86 86),(R Z5419 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1441,Z6662,Z1441,Z1441⟩,Z2628,(R (R Z4102 u76 76) u112 112)⟩,⟨⟨Z567,Z6046,Z567,Z567⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7452 u64 64) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z3024 u60 60),Z4370⟩,⟨⟨Z972,Z6250,Z972,Z972⟩,(R u39 Z1995 39),Z3331,(R (R (R Z4924 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5236 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z6524,Z1307,Z1307⟩,(R u113 Z2509 113),Z3800⟩,⟨⟨Z354,(R Z5526 u107 107),Z354,Z354⟩,⟨(R u93 Z1487 93),(R Z6706 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2781 u120 120),(R Z4164 u106 106)⟩,⟨⟨Z693,Z6088,Z693,Z693⟩,⟨(R (R Z1817 u103 103) u107 107),Z7517,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u124 (R u108 Z3088 108) 124),(R (R Z4676 u107 107) u112 112)⟩,⟨⟨Z998,(R Z6294 u80 80),Z998,Z998⟩,(R u45 Z2084 45),Z3434,(R (R Z4955 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5266 u15 15) u79 79),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1358,(R Z6566 u64 64),Z1358,Z1358⟩,(R u49 Z2528 49),Z3881⟩,⟨⟨Z386,Z5942,Z386,Z386⟩,⟨(R u29 Z1503 29),(R Z7077 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2838 u103 103) u120 120),(R (R (R Z4232 u15 15) u79 79) u107 107)⟩,⟨⟨Z795,Z6132,Z795,Z795⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7707,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4771 u15 15) u79 79)⟩,⟨⟨Z1024,(R (R Z6346 u64 64) u80 80),Z1024,Z1024⟩,(R u45 Z2312 45),Z3585,(R (R Z5061 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5068 u15 15) u79 79) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z6366,Z1035,Z1035⟩,(R u109 Z2318 109),Z3619⟩,⟨⟨Z173,(R (R Z5284 u15 15) u79 79),Z173,Z173⟩,⟨Z1368,Z6580,Z1368,Z1368⟩,(R u113 Z2549 113),(R Z3974 u76 76)⟩,⟨⟨(R u65 Z434 65),Z5966,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),(R Z7188 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u56 (R u24 Z2847 24) 56),(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6150,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7771,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z3179 u64 64),(R (R (R Z4778 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5192,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1153 24),Z6414,(R u24 Z1153 24),(R u24 Z1153 24)⟩,(R u45 Z2338 45),Z3682⟩,⟨⟨Z262,(R Z5345 u106 106),Z262,Z262⟩,⟨Z1413,Z6616,Z1413,Z1413⟩,(R u49 Z2591 49),(R (R (R Z4054 u15 15) u76 76) u79 79)⟩,⟨⟨(R Z510 u106 106),Z6016,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1590 93),(R Z7400 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2979,(R Z4322 u86 86)⟩,⟨⟨Z933,Z6212,Z933,Z933⟩,Z1972,(R u124 Z3291 124),(R Z4854 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5221 u15 15) u79 79) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1215 24),Z6494,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R Z2457 u44 44),Z3759⟩,⟨⟨(R u39 Z310 39),(R (R Z5438 u86 86) u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1450,(R Z6672 u64 64),Z1450,Z1450⟩,(R u113 Z2708 113),Z4126⟩,⟨⟨Z577,Z6062,Z577,Z577⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7478 u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z3034 124),(R Z4444 u106 106)⟩,⟨⟨Z986,Z6260,Z986,Z986⟩,(R u39 Z2032 39),Z3351,(R (R (R (R Z4931 u15 15) u76 76) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5247 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,Z6540,Z1327,Z1327⟩,(R u113 Z2514 113),Z3855⟩,⟨⟨(R u24 Z361 24),(R Z5718 u106 106),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨(R u93 Z1492 93),Z6798,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2786 u86 86) u120 120),(R (R Z4190 u15 15) u79 79)⟩,⟨⟨(R Z719 u80 80),(R Z6100 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7541,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u124 Z3093 124),(R Z4740 u76 76)⟩,⟨⟨Z1003,(R Z6310 u80 80),Z1003,Z1003⟩,(R Z2158 u44 44),Z3471,(R Z4991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5079,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u88 88),Z6378,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2324 109),Z3635⟩,⟨⟨(R u100 Z180 100),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1383,Z6588,Z1383,Z1383⟩,(R u113 Z2555 113),(R Z3990 u86 86)⟩,⟨⟨Z460,Z5980,Z460,Z460⟩,⟨(R u93 Z1530 93),(R Z7197 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u56 (R u24 Z2856 24) 56),Z4262⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6164,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1931,(R Z7811 u64 64),Z1931,Z1931⟩,Z3205,(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5199 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z6426,Z1193,Z1193⟩,(R u109 Z2365 109),Z3710⟩,⟨⟨Z270,(R Z5384 u107 107),Z270,Z270⟩,⟨Z1425,Z6624,Z1425,Z1425⟩,(R u113 Z2605 113),(R (R Z4064 u76 76) u86 86)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z6028 u64 64),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u24 Z1623 24),(R Z7407 u80 80),(R u24 Z1623 24),(R u24 Z1623 24)⟩,Z2990,(R (R Z4344 u86 86) u106 106)⟩,⟨⟨Z958,Z6220,Z958,Z958⟩,Z1976,(R (R Z3314 u112 112) u120 120),(R (R Z4906 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5226 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6502,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨⟨(R Z347 u79 79),(R (R Z5457 u86 86) u106 106),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 Z1468 29),Z6680,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u56 Z2736 56),Z4134⟩,⟨⟨Z618,Z6070,Z618,Z618⟩,⟨(R Z1735 u36 36),Z7490,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u124 Z3080 124),(R Z4596 u106 106)⟩,⟨⟨Z991,Z6272,Z991,Z991⟩,(R u39 Z2039 39),Z3357,(R Z4941 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,Z6552,Z1348,Z1348⟩,(R u113 Z2518 113),Z3873⟩,⟨⟨Z366,Z5879,Z366,Z366⟩,⟨(R u93 Z1496 93),(R Z6902 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z788,(R Z6110 u80 80),Z788,Z788⟩,⟨(R u100 Z1854 100),(R Z7545 u64 64),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u124 (R u108 Z3097 108) 124),(R Z4753 u86 86)⟩,⟨⟨(R u24 Z1007 24),(R Z6318 u80 80),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2206,Z3495,(R Z5010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5093 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z6390,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2330 45),Z3644⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5306 u15 15) u79 79) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,Z6596,Z1395,Z1395⟩,Z2575,Z3998⟩,⟨⟨Z472,Z5996,Z472,Z472⟩,⟨(R u29 Z1554 29),Z7202,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2928 113),(R Z4286 u106 106)⟩,⟨⟨Z904,Z6190,Z904,Z904⟩,Z1940,Z3209,(R Z4800 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5209 u15 15) u79 79) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1202 24),Z6434,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u45 (R u39 Z2384 39) 45),Z3733⟩,⟨⟨Z291,(R Z5401 u106 106),Z291,Z291⟩,⟨(R Z1438 u60 60),Z6656,(R Z1438 u60 60),(R Z1438 u60 60)⟩,(R u113 Z2615 113),(R Z4088 u76 76)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z6038,(R (R (R Z563 u76 76) u79 79) u107 107),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,⟨(R Z1655 u80 80),(R Z7439 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3015,(R Z4364 u86 86)⟩,⟨⟨Z968,Z6238,Z968,Z968⟩,(R u39 Z1987 39),Z3320,(R (R (R Z4921 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5233 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z6514,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2505 49),Z3794⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z5475 u86 86) u107 107),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u29 Z1483 29),Z6694,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2754,Z4144⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6082,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,(R Z7500 u64 64),Z1765,Z1765⟩,(R u124 Z3085 124),Z4620⟩,⟨⟨(R u24 Z995 24),Z6282,(R u24 Z995 24),(R u24 Z995 24)⟩,(R u56 Z2050 56),Z3373,(R (R Z4947 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5261 u15 15) u79 79) u106 106),Z141,Z141⟩,⟨Z1355,Z6560,Z1355,Z1355⟩,(R u49 Z2524 49),Z3878⟩,⟨⟨(R u24 Z372 24),Z5923,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1500,Z7012,Z1500,Z1500⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4212 u15 15) u79 79)⟩,⟨⟨Z792,Z6126,Z792,Z792⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7582,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4768 u15 15) u79 79)⟩,⟨⟨Z1018,(R Z6332 u80 80),Z1018,Z1018⟩,(R u45 Z2298 45),Z3505,(R (R (R Z5058 u15 15) u79 79) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5143 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1111 24),Z6406,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2334 45),Z3672⟩,⟨⟨Z247,(R (R Z5321 u86 86) u107 107),Z247,Z247⟩,⟨Z1409,Z6608,Z1409,Z1409⟩,(R u49 Z2587 49),(R Z4032 u112 112)⟩,⟨⟨Z502,Z6008,Z502,Z502⟩,⟨(R u29 Z1568 29),Z7312,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2965,(R Z4314 u86 86)⟩,⟨⟨Z924,Z6200,Z924,Z924⟩,Z1962,(R Z3235 u64 64),Z4815⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5215 u15 15) u79 79) u86 86) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1209 24),Z6442,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 (R u39 Z2396 39) 45),Z3739⟩,⟨⟨(R Z297 u86 86),(R Z5429 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u124 Z1443 124),Z6664,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2652 u36 36) u60 60),(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z570,Z6050,Z570,Z570⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7453 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 Z3026 124),Z4386⟩,⟨⟨Z979,Z6252,Z979,Z979⟩,(R u39 Z1996 39),Z3333,(R (R (R Z4925 u15 15) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5238 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1319,Z6528,Z1319,Z1319⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R u24 Z356 24),Z5589,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1488 93),(R Z6708 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2782 u86 86) u120 120),(R Z4170 u112 112)⟩,⟨⟨Z694,Z6090,Z694,Z694⟩,⟨(R u100 Z1845 100),Z7523,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u124 Z3089 124),Z4732⟩,⟨⟨Z999,(R Z6298 u80 80),Z999,Z999⟩,Z2144,Z3452,(R (R Z4957 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5267 u15 15) u79 79),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1359,(R Z6568 u64 64),Z1359,Z1359⟩,(R u49 Z2529 49),Z3882⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5947,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1504 29),(R (R Z7081 u64 64) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2839 u103 103),(R (R (R Z4234 u15 15) u79 79) u112 112)⟩,⟨⟨Z796,Z6134,Z796,Z796⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7726 u64 64),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4772 u15 15) u79 79)⟩,⟨⟨Z1025,Z6350,Z1025,Z1025⟩,(R u109 Z2313 109),Z3595,(R (R Z5062 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20095 ok20095)
