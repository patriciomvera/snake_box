import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s34780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 1117010363385823267) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059348295822) (lf 1116988373153349678) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194343) (lf 130851011411976) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 11437260579116744491030) (lf 1080962874132037662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401673) (lf 8855355989767643299894) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 828752501456273430) (lf 2023543) (lf 2023543))) (node (node (lf 1220741) (lf 918841537642201128) (lf 1220741) (lf 1220741)) (node (lf 2072765) (lf 9297969753449839362088) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 9372081006510169096264) (lf 1990851) (lf 1990851)) (node (lf 9187586568371679461560) (lf 15839199340) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8412526040113556504708) (lf 109964249595968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 94564442964012) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 1130538756467507222) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 8560262136579375169606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 139648916504672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469747699730) (lf 963869282075672628) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 62129856913489) (lf 972852292208951304) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1207006484530044938) (lf 94562496643102) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 7010591510958326464662) (lf 6442975262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 9298276005921082507318) (lf 778315) (lf 778315)) (node (lf 140204444672215) (lf 140749837615126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870385950048390) (lf 94568939520044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223028284) (lf 7896107275837910876200) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 1117010363385905238) (lf 15638241445) (lf 15638241445)) (node (lf 139104664527037) (lf 15570108496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486285992611741450374) (lf 138549404860480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 9298122878036193493036) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 16846258284) (lf 15906726059) (lf 15906726059)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3260771) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 1080956277062172702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 9371864822732938641460) (lf 16443285653) (lf 16443285653)) (node (lf 140753663525096) (lf 134149814779916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13758734477) (lf 112161125400606) (lf 13758734477) (lf 13758734477)) (node (lf 499755) (lf 1135019264605519902) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 117654187327552) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957162926262) (lf 134151425392676) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551816850382935736334) (lf 107214061436974) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681079912863791333380) (lf 1116985074618466344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 9372063014101892137072) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099733975230) (lf 17181884534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402121) (lf 1117002666804314179) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679563) (lf 9297969756748374245422) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 138003205521488) (lf 132507057873101) (lf 132507057873101)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3195253) (lf 4764917767) (lf 4764917767)) (node (lf 101716973625493) (lf 819750793317302302) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 918834384642506806) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114419) (lf 12349194254) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155209) (lf 138549404860446) (lf 1155209) (lf 1155209)) (node (lf 1466539) (lf 1144052852273938462) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 918844281589432392) (lf 843877) (lf 843877)) (node (lf 136905775456473) (lf 12349390886) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274378863047984037892) (lf 900819985864613942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 7896017206044386557996) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 140754333794312) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 140751985377368) (lf 3219847) (lf 3219847))) (node (node (lf 11611234443) (lf 1117004868713644108) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 1144009971319963694) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 76974940848136) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 1135024764781297750) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770662473870) (lf 9298276001523035996206) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 101164197216264) (lf 16175194287) (lf 16175194287))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544503480342) (lf 100059853537310) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 963870382258569270) (lf 8120967257) (lf 8120967257)) (node (lf 69827109511255) (lf 12349259798) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838659603) (lf 107213658783784) (lf 5838659603) (lf 5838659603)) (node (lf 4362592287) (lf 7896026211044618059816) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 9298122895628379537484) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 2097336) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 112163272884288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 1144008871808335916) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803241) (lf 1130538757407031332) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244303) (lf 1098997064119550032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1144046259834699888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 1135006070465888308) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 6051171644292049518604) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13758472331) (lf 98959536447518) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 139646432968734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 963880277192015936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775308983) (lf 8781623039076013375510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5972877321) (lf 1135001675037114412) (lf 5972877321) (lf 5972877321)) (node (lf 21475369022) (lf 9371846801737359360040) (lf 21475369022) (lf 21475369022)) (node (lf 16443547845) (lf 9298239994716249522262) (lf 16443547845) (lf 16443547845)) (node (lf 1153060609606910140) (lf 2097232) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 22542605918217) (lf 139646432993344) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 1135001672419639340) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 2097403) (lf 1941613) (lf 1941613)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 810742494416699422) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154513055892) (lf 9298122882434240004148) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896691) (lf 972878683977744396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215988393071165446) (lf 117653516083230) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516139) (lf 1117010363385823262) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1144031961552699456) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393817) (lf 891813892295540772) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572064459407374) (lf 918833285130903604) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 112713432342661) (lf 9372080988917983051816) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 138004682096667) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002353) (lf 1044942878038360132) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 128105521160329) (lf 1144024269602144328) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 7896026214343152943150) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 17181925456) (lf 130307900154029) (lf 130307900154029)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 963865983540641822) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1116992771199598646) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 675621313334919188) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570224147) (lf 139646432993310) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 963880277863219272) (lf 1892581) (lf 1892581)) (node (lf 141303956283609) (lf 129753513033766) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 95119098552453) (lf 963870381587324982) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 1130531059214909452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326211) (lf 891820483728162884) (lf 3326211) (lf 3326211))) (node (node (lf 8633859947400709554314) (lf 1135019267223158860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713499443340) (lf 9371846805035894243374) (lf 112713499443340) (lf 112713499443340)) (node (lf 9298240007367613317292) (lf 675614716265152520) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 131948912312387) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 7527091336166825705524) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 882780299124572168) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091735) (lf 100062001020958) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 9371909859828724056118) (lf 16711885015) (lf 16711885015)) (node (lf 69826975260727) (lf 127553416003606) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838659591) (lf 1144006675268616232) (lf 5838659591) (lf 5838659591)) (node (lf 8523341879) (lf 9371765736944066543656) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 1135019264605683788) (lf 7315693637) (lf 7315693637)) (node (lf 2072701) (lf 127556503011396) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 6442975267) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 7896125292435443646508) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579048063144) (lf 1130533259983028262) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424537) (lf 9003056061838852423768) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 3557187603) (lf 1144050653250650179) (lf 3557187603) (lf 3557187603)) (node (lf 16443449555) (lf 8855337974269622157364) (lf 16443449555) (lf 16443449555)) (node (lf 141303419363565) (lf 90169349013516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11610988677) (lf 100060054863902) (lf 11610988677) (lf 11610988677)) (node (lf 136901614297257) (lf 1080973869248479262) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728715) (lf 1135017065582231616) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 12349374500) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 153937533648904) (lf 95668450885678) (lf 153937533648904) (lf 153937533648904)) (node (lf 614467) (lf 9150503887250951602216) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9372081014206750490710) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529086) (lf 129757942218856) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1333122667058085924) (lf 963880277192015939) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1044953874296258756) (lf 9372080991117006307372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 138001863278660) (lf 68727060930637) (lf 68727060930637)) (lf 3260711))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950764670996) (lf 918828887084204062) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 48934106488855) (lf 1135006070466150452) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 6442999838) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558540946620442) (lf 136347495694366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2089183) (lf 139646433230912) (lf 2089183) (lf 2089183)) (node (lf 1693419988264484952) (lf 7969876235535350530084) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1351843) (lf 98966986031156) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 7895990184446622285868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1130480481410842632) (lf 16040911015) (lf 16040911015)) (node (lf 1157564759124410608) (lf 972886383511928902) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 8560118005452542083208) (lf 963882483530252364) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388921869) (lf 9371765740242601426990) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 1130534363923857512) (lf 139104396091597) (lf 139104396091597)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 1135002771930857502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 7896107283534492270646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 12349243412) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 9150359772062875484200) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 9371909869724328706120) (lf 1876131) (lf 1876131)) (node (lf 136905641107641) (lf 8560262118987189125158) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413499013) (lf 107214598307894) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 7896026213243641315372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 16845488142) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 972885277557784644) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865973856059428) (lf 1144026463994478659) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040681671) (lf 9298077843139431333934) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 7969741112153366380552) (lf 69826572574767) (lf 69826572574767)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 136352529055840) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890756684) (lf 9150404814656219037748) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9372026984762366017710) (lf 891787498379329544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 42334217674757) (lf 10939293760) (lf 42334217674757) (lf 42334217674757)) (node (lf 135802102669463) (lf 1144014369366392862) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1144014369366736950) (lf 778333) (lf 778333)) (node (lf 140204444672243) (lf 17181098006) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145159) (lf 94568939257900) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 92365419708456) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 9298276018015710412876) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050138345532) (lf 127556637229126) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 131954482479168) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 9371864818334892130348) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052578913616040) (lf 16845946950) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 774711497837576222) (lf 16308936883) (lf 16308936883)) (node (lf 16443400341) (lf 918833286473154612) (lf 16443400341) (lf 16443400341)) (node (lf 1153054011731837160) (lf 8560027917512914272268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758734477) (lf 4496818206) (lf 13758734477) (lf 13758734477)) (node (lf 136351858475176) (lf 963882476215304222) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321741) (lf 1080976068271767616) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363734) (lf 118758262374436) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1220749) (lf 918829992434565166) (lf 1220749) (lf 1220749)) (node (lf 1663171) (lf 8855401018067335692328) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1135043453861691488) (lf 7986864231) (lf 7986864231)) (node (lf 141304358953199) (lf 135255768875116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 92919941079177) (lf 109964249792584) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 7896017207143898185774) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 59930162339885) (lf 138001997496390) (lf 59930162339885) (lf 59930162339885)) (lf 3375405))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 1116987273641295902) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 9372026952319524274228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306044981) (lf 7305649321597894688782) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11745222791) (lf 131954482479134) (lf 11745222791) (lf 11745222791)) (node (lf 2056381) (lf 1135039055815114782) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348696) (lf 1135043453861691456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775554745) (lf 8560262117887677497380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 1116991671687995444) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 6715425585324827770924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 137997836746760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304157634800) (lf 127555697705040) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 3154485291) (lf 112163273048140) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 95663954591790) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 900818886352863262) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 9298059833138968330294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 972878684514615316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925139) (lf 900812289283219496) (lf 12147925139) (lf 12147925139)) (node (lf 1548469) (lf 783718700582027304) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 9150666034429723279432) (lf 1892515) (lf 1892515)) (node (lf 136904835801273) (lf 13289062470) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6641602578041397330052) (lf 1135007172595253302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 9297978762848117375020) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915945) (lf 10066550806) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227913) (lf 1153040265016705092) (lf 3227913) (lf 3227913))) (node (node (lf 95119232770189) (lf 117660831187030) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 9150548926545760272430) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735787) (lf 9127460872) (lf 140203907735787) (lf 140203907735787)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 1117010363385823299) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855441318030) (lf 1135002771931267118) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192058031) (lf 17180983304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (node (lf 11437512784544503578662) (lf 1116991671687872542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 9150503894947532996662) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511283) (lf 7231862349700968775702) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1482901) (lf 963862690173468712) (lf 1482901) (lf 1482901)) (node (lf 1564735) (lf 819747495453573160) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 963882476886474828) (lf 1990819) (lf 1990819)) (node (lf 2056315) (lf 15973417070) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 112155286831139) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1080958476085624876) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899561) (lf 16845668388) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293453) (lf 8707836089169320017990) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 139646433230915) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761491) (lf 98962489475124) (lf 1761491) (lf 1761491)) (node (lf 62129722695761) (lf 1044909887320621064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1207006484530044932) (lf 95668450738206) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9076653869361651925158) (lf 131948912050206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007711) (lf 9372062982216054931510) (lf 1007711) (lf 1007711)) (node (lf 140204444672183) (lf 8560172038198548529174) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959222406) (lf 94564442988588) (lf 117659959222406) (lf 117659959222406)) (node (lf 175926223028284) (lf 900812290893873192) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 1135024762163822678) (lf 16443613413) (lf 16443613413)) (node (lf 1153060609606975724) (lf 15838576720) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8486322021408760414342) (lf 138546787147840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906183) (lf 9371909854331165917228) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 16846274670) (lf 16040943819) (lf 16040943819)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1116985074618007582) (lf 1482805) (lf 1482805)) (node (lf 134154915823812) (lf 963869282746941492) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986913395) (lf 17181016076) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 112155286855710) (lf 1171471) (lf 1171471)) (node (lf 499739) (lf 1144026463994478622) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1080981565829988416) (lf 8523620447) (lf 8523620447)) (node (lf 9372058511608756486326) (lf 135250937036836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960965571011592206) (lf 1116988376039227438) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940559313576148996) (lf 1134999473396383784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 9372081028500401651824) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099197104318) (lf 891820490707484740) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168319113) (lf 1117002671837872200) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 9371756733043346669614) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 138004279394384) (lf 132507057873069) (lf 132507057873069)) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025317) (lf 95661806960670) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 963870381587300406) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641320629) (lf 9530114062) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9530605704) (lf 138546787147806) (lf 9530605704) (lf 9530605704)) (node (lf 2056371) (lf 6641602578033813061672) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 9150503904843137646664) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 11140726822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512007) (lf 810742497369554988) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 1130484879725854732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227907) (lf 1062977067757174888) (lf 3227907) (lf 3227907))) (node (node (lf 15772000427) (lf 1117004865827602499) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 7896107279136445759534) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 828743704423596040) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 1135024762163740739) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 9372062977818008420398) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 972878683709308936) (lf 17114718443) (lf 17114718443))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 900819985864507422) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 8855401025763917086774) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511223) (lf 108861718052886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 2080563207) (lf 1080956280485314600) (lf 2080563207) (lf 2080563207)) (node (lf 8523358271) (lf 819747497601056808) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 9371909871923351961676) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 108864805060676) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 117653516058659) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 7896107278036934131756) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 11140382747) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326223) (lf 140751984590928) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 1135043456478969976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1144013269854847028) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 6051198665889813790732) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13758472331) (lf 98966985670686) (lf 13758472331) (lf 13758472331)) (node (lf 9076653868811560468630) (lf 918844280247222302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 109957605818432) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 1153040261929697302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972860937) (lf 1144008874291871788) (lf 5972860937) (lf 5972860937)) (node (lf 21475369020) (lf 7896125290236420390952) (lf 21475369020) (lf 21475369020)) (node (lf 16443547813) (lf 9372026971011221946454) (lf 16443547813) (lf 16443547813)) (node (lf 1139548161054703804) (lf 130856380121176) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57727112241189) (lf 139651063988288) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 1144008871808598060) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 16845832272) (lf 68727060930667) (lf 68727060930667)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 11363464594523139899412) (lf 819749693805658142) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134154915709076) (lf 9371909858729212428340) (lf 134154915709076) (lf 134154915709076)) (node (lf 16577880275) (lf 1062950676525318156) (lf 16577880275) (lf 16577880275))) (node (node (lf 1215997189164187654) (lf 117660831105054) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516123) (lf 1135024762163740702) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 131948912312384) (lf 8523603999) (lf 8523603999)) (node (lf 66528440295513) (lf 972878685588357156) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1335331) (lf 963869282075574307) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 6641611587432091074604) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 138005084799003) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969585) (lf 1062957276547874884) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 828755251310133384) (lf 963882476215304227) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 819750796135940142) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 1130531064315183192) (lf 139104396091621) (lf 139104396091621)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3277175) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 95663954444318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1135007169977516086) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 90169885884436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 139651063988254) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 7895981175048344272936) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 8855401035659521736776) (lf 1925349) (lf 1925349)) (node (lf 141303956283577) (lf 134151559610406) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 125905692598437) (lf 963877534855512118) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036103) (lf 9371756731943835041836) (lf 14430036103) (lf 14430036103)) (node (lf 108807751456828358694338600) (lf 1130533258238197772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3416479) (lf 7969885260326791331908) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 7896125293534955274286) (lf 129756131049612) (lf 129756131049612)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 131954482479200) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396716473473078755400) (lf 7896026217641687826484) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 7969876220142187741192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 909820592747806859) (lf 3473791) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802505339063) (lf 1080963973643681822) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043081) (lf 1080963973644025910) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975162455) (lf 129752439291926) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5838921751) (lf 1144021519011135528) (lf 5838921751) (lf 5838921751)) (node (lf 4228243487) (lf 900812289283194920) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 1144026463994642508) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050675347548) (lf 17181474884) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100616656707719) (lf 10939531328) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 918828888426643500) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 1507451) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473689))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 7717953587) (lf 1144050657881211000) (lf 7717953587) (lf 7717953587)) (node (lf 14564352149) (lf 9298059832039456702516) (lf 14564352149) (lf 14564352149)) (node (lf 141303419363561) (lf 828752500785184780) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13758472325) (lf 107214597963806) (lf 13758472325) (lf 13758472325)) (node (lf 136901614280873) (lf 1117002666804314142) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056403) (lf 1144024264971190336) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 107763145932836) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153937533632520) (lf 95662008434734) (lf 153937533632520) (lf 153937533632520)) (node (lf 680003) (lf 9298077839840896450600) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1117024657037197408) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902398014) (lf 130857453863016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1333122667058085896) (lf 963880284506996808) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 972888033719779464) (lf 810743594733699118) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 1130522266879852612) (lf 68727060930605) (lf 68727060930605)) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 963864884028997662) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1144013269855109172) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306159669) (lf 90169483231246) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1171591) (lf 13087014942) (lf 1171591) (lf 1171591)) (node (lf 1564861) (lf 138546787385374) (lf 1564861) (lf 1564861)) (node (lf 53332690018385) (lf 1117024657037197376) (lf 53332690018385) (lf 53332690018385)) (node (lf 1693419988130267224) (lf 8560172045895129923620) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1368227) (lf 98962489499700) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 783720899605282860) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 16845438984) (lf 16577781959) (lf 16577781959)) (node (lf 141304291885304) (lf 1044943977549987910) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1044936279962468488) (lf 112156629106723) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162629) (lf 900815587818078254) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 1130537662458789992) (lf 139104396091565) (lf 139104396091565)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 1144009971319816222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 900819987475267638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 9932767252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 945853788350218387) (lf 92369916002344) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107765) (lf 9371720700947792756776) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1117002666804510792) (lf 1925351) (lf 1925351)) (node (lf 141303956185305) (lf 9002983976757023670310) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 125906229502117) (lf 1080963977066709046) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 819749696624312364) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 16845537300) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 1044942872669454404) (lf 3383707) (lf 3383707))) (node (node (lf 11068532857727317475340) (lf 1144026468625399884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13624729743) (lf 9371864819434403758126) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 12349145096) (lf 69826438324271) (lf 69826438324271)) (lf 3162439)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 138549404860512) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756680) (lf 9297978767246163886132) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 7969885227341442498568) (lf 1974385) (lf 1974385))) (node (node (lf 1206988890263601156) (lf 136350381572163) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 100617327796375) (lf 109955995140126) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 9150666024534118629430) (lf 761939) (lf 761939)) (node (lf 136905775538391) (lf 882806692101259286) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100065692762246) (lf 900814494413422636) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325175) (lf 1134999473396121640) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 9372062994310682837068) (lf 15906709733) (lf 15906709733)) (node (lf 114852565098911132447113276) (lf 135253218738246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427527) (lf 136350381572160) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745161) (lf 963864884700430380) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 2056272) (lf 7449976939) (lf 7449976939)) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 92363272028190) (lf 12282388627) (lf 12282388627)) (node (lf 16443449541) (lf 8855355988668131672116) (lf 16443449541) (lf 16443449541)) (node (lf 132507124990184) (lf 9002749775282748817420) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988677) (lf 13086752798) (lf 11610988677) (lf 11610988677)) (node (lf 136351858458792) (lf 112156629106718) (lf 136351858458792) (lf 136351858458792)) (node (lf 8389402717) (lf 1117004865827602496) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 127554355527716) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1548437) (lf 963865983540813870) (lf 1548437) (lf 1548437)) (node (lf 1728707) (lf 9150548923247225389096) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1144050653250650208) (lf 7449927751) (lf 7449927751)) (node (lf 141304358953151) (lf 17181802604) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128104447402149) (lf 1080973869248479299) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 810743596881182766) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 1130522267014070342) (lf 68726792233005) (lf 68726792233005)) (lf 3391789))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 103916265447589) (lf 1135001672419213342) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 9298276004821570879540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329300533) (lf 8560027918612425900046) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9597722761) (lf 136350381572126) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 1144046255204073502) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 1144050653250650176) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300009) (lf 9076770951952484466724) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29140078370853) (lf 100066497396790) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 810742495222071340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130522262853320712) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 129754720993360) (lf 3162371) (lf 3162371))) (node (node (lf 3020251147) (lf 1080976071694614604) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947140) (lf 1080959575597252654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1130537662861443182) (lf 130307497500845) (lf 130307497500845)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 65424633258007) (lf 918833285130780702) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 9371846809433940754486) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 972858889278717972) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220755) (lf 900827139132686376) (lf 1220755) (lf 1220755)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9298239987019668127816) (lf 1990891) (lf 1990891)) (node (lf 9445854497302812360920) (lf 1507408) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 900814488306450476) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 10067337238) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 972886377069412422) (lf 3293449) (lf 3293449))) (node (node (lf 130303739125925) (lf 1080981565829988387) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 9298122879135705120814) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 118756383326216) (lf 16175194347) (lf 16175194347)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 1062952877763674276) (lf 1117010368419266646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 1144009971320225838) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114734831) (lf 882806691161735176) (lf 17114734831) (lf 17114734831))) (node (node (lf 13490266249) (lf 3473789) (lf 13490266249) (lf 13490266249)) (node (lf 11437512784544503578646) (lf 1135006070465789982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 9298077847537477845046) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440377399) (lf 7305649325995941199894) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1237015) (lf 963877533915988008) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7379517376979811090472) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 8855401037858544992332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 16376070260) (lf 1024123) (lf 1024123))) (node (node (lf 30239724216359) (lf 112161125400640) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 1116987273641459756) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 1130512369127571492) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 1153040265150922822) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 139651063988320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1990867) (lf 1080962874132135988) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 8560262102494514708488) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155211) (lf 95662008287262) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 136347495432222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 9372080996614564446262) (lf 778267) (lf 778267)) (node (lf 136905775440087) (lf 8560181045397803286550) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1543675913) (lf 107213927219244) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 8855337967672552390696) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 1144031961552781398) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345131196) (lf 15972810832) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707295297670) (lf 138551552344128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 1080958476085887020) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 16846323828) (lf 16040943787) (lf 16040943787)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 1134999473395925022) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761350267028) (lf 8855401024664405458996) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986896979) (lf 882806691430170636) (lf 7986896979) (lf 7986896979))) (node (node (lf 25840603750411) (lf 112163272884254) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007677) (lf 117654187327518) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 1117010363385823296) (lf 6510338079) (lf 6510338079)) (node (lf 2039929) (lf 17181212708) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 1144021519413788718) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940561512599404548) (lf 1144006672785342504) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 9372081032898448162936) (lf 16040927463) (lf 16040927463)) (node (lf 9408965512754617893054) (lf 107764488208452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128105521160357) (lf 1135017065582231619) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 819750793988456494) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 138004547862608) (lf 139104127639757) (lf 139104127639757)) (lf 3424565))) (node (node (node (lf 9597689991) (lf 3211639) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025301) (lf 900815587817930782) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 100062001102902) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 17181032462) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 138551552344094) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 6715389554328785485864) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 9298077857433082495048) (lf 843811) (lf 843811)) (node (lf 136905775325369) (lf 118758396592166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88255274414894044026257412) (lf 918834384642531382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 8855247897879028072492) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 16845471756) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260675) (lf 140753059119208) (lf 3260675) (lf 3260675))) (node (node (lf 11745452171) (lf 1117004870861127756) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 900815589428756526) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 666607517010395144) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1144031961552699459) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 9372080992216517935150) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 1044936277747367944) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 918834384642424862) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900407449987498056) (lf 9150548930943806783542) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440148023) (lf 10066984982) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691241495) (lf 1116985077504344104) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 9150404808059149271080) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1080976068271931468) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 13153992772) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 117658683621440) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 900814489917128748) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835670185) (lf 16845684774) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375385) (lf 140753326932048) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1135043453861691459) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 7896107282434980642868) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792527921232) (lf 6051207673089068548108) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 112711552835723) (lf 98960543219742) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107974313) (lf 963880277192015902) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 1080973869248479296) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 91270471270436) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261056275651919880) (lf 810743593928343587) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 565315) (lf 918826689403387944) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 9298276023513268551766) (lf 15369543845) (lf 15369543845)) (node (lf 2089087) (lf 135254426697816) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 918844280247222339) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9372026947921477763116) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 138004548485228) (lf 68726792478797) (lf 68726792478797)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764785700) (lf 94562295316510) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761367) (lf 1080962874132398132) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1153040261258608652) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 6442737694) (lf 11745222795) (lf 11745222795)) (node (lf 1007679) (lf 1144031961552699422) (lf 1007679) (lf 1007679)) (node (lf 1827031) (lf 136347495694400) (lf 1827031) (lf 1827031)) (node (lf 66528306077785) (lf 1044936279626416164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 15369609413) (lf 783720897457799212) (lf 15369609413) (lf 15369609413)) (node (lf 16577847527) (lf 138005219033115) (lf 16577847527) (lf 16577847527)) (node (lf 141304224751857) (lf 140750643200068) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1044936279962468516) (lf 963882481382768716) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 8855256906177794457646) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1130538760896692312) (lf 132507057823949) (lf 132507057823949)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3309943) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 1080959575597105182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1144014369366474806) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980582645) (lf 828752501322055700) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 774711501327269928) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 9150548940839411433544) (lf 1990885) (lf 1990885)) (node (lf 136905641238745) (lf 17181229094) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517145063557) (lf 100066497658934) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 819749694476828716) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487591464) (lf 1130534357749841932) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3449251) (lf 8560181070686570725444) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 1135019269370642508) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 918829987938271278) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929839) (lf 7969732104954111623176) (lf 62129856929839) (lf 62129856929839)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 136350381572192) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060552) (lf 819754094670823476) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1116992771199516702) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1116992771199860790) (lf 16711885001) (lf 16711885001)) (node (lf 69826975031351) (lf 134150485868566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 918826688061112360) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 9150666036628746534988) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675347516) (lf 13288210502) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005875314855) (lf 6442999872) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 9150503889449974857772) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150634525732254580904) (lf 2056376) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 1144052852273938499) (lf 12282405043) (lf 12282405043)) (node (lf 16443400389) (lf 9371846808334429126708) (lf 16443400389) (lf 16443400389)) (node (lf 141303419347177) (lf 7231862344203410636812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1417357) (lf 4295254046) (lf 1417357) (lf 1417357)) (node (lf 101717040857256) (lf 1135017065582231582) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056395) (lf 963882476215304256) (lf 2056395) (lf 2056395)) (node (lf 140204310192311) (lf 108862657576996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 253979) (lf 107214061174830) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 9371864816135868874792) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1135039055815114848) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544365527102) (lf 17181769832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1333122667058069512) (lf 109962102308936) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1044945627757707400) (lf 7379508373079091216430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 94564442800158) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 9150666023434607001652) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 828752500919402510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1433743) (lf 131952334995486) (lf 1433743) (lf 1433743)) (node (lf 1548467) (lf 139646433230878) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1135039055815114816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956300021) (lf 9076680879959936892964) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1400995) (lf 107214464090164) (lf 1400995) (lf 1400995)) (node (lf 12027736550504451858498) (lf 9297942734051098345516) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 1130511267736879112) (lf 16577781927) (lf 16577781927)) (node (lf 141304291885296) (lf 140750777417798) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1044936279962452104) (lf 112161125564492) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 918829986595995694) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 1130538761970434152) (lf 132507057627309) (lf 132507057627309)) (lf 3473723))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 819754091852234782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 8855337975369133785142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 17181081620) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 107213658521640) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 783718698434543656) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1135017065582428232) (lf 1990887) (lf 1990887)) (node (lf 141303956185273) (lf 1153040263003439142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125905692565637) (lf 1116992774085738550) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 8855256905078282829868) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 138001058529300) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 140750642348100) (lf 3178761) (lf 3178761))) (node (node (lf 11068532865973856059404) (lf 117658683703382) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040681615) (lf 963865984212058158) (lf 16040681615) (lf 16040681615)) (node (lf 69826438291503) (lf 107761266884616) (lf 69826438291503) (lf 69826438291503)) (lf 3211591)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 138546787385411) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 900818886352961588) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1207006482449645572) (lf 92369915805726) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135801968418967) (lf 112155286831134) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 9298239977124063477814) (lf 1007709) (lf 1007709)) (node (lf 136905775538359) (lf 891813891356016662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117657878806662) (lf 963864889196724268) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325167) (lf 1144006672785080360) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 9372081008709192351820) (lf 16443580645) (lf 16443580645)) (node (lf 141304224719085) (lf 17181491270) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6715398561535624495238) (lf 136347495456832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125765) (lf 8855401020266358947884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 16846094424) (lf 16040960235) (lf 16040960235)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 918826688060915742) (lf 16308953267) (lf 16308953267)) (node (lf 14564237461) (lf 9150503893848021368884) (lf 14564237461) (lf 14564237461)) (node (lf 140753663541484) (lf 12349177868) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13758472325) (lf 109955995164702) (lf 13758472325) (lf 13758472325)) (node (lf 516157) (lf 1080976068271767582) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1135019264605519936) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 129753378816036) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1548429) (lf 95668451147822) (lf 1548429) (lf 1548429)) (node (lf 11953940561512800755778) (lf 9298122875837170237480) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927719) (lf 1144052852273938528) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099734106334) (lf 17181818990) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101716168335497) (lf 1080973874818842696) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1130531063107223622) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457325))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447573) (lf 1144008871808172062) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 9372080995515052818484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724918087124272316468) (lf 9002749776382260445198) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1171597) (lf 136347495456798) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 1135043453861691422) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 1144052852273938496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956299993) (lf 1153040262869221412) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 29140078338053) (lf 100060054945846) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504384708614) (lf 7379508371979579588652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642313) (lf 1130531058946473992) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 135252279214160) (lf 3187075) (lf 3187075))) (node (node (lf 7181033515) (lf 1080976068271767619) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947084) (lf 1116988373153087534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1130538762373087342) (lf 139104127393965) (lf 139104127393965)) (lf 3375425))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65425170161703) (lf 963869282075574302) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 7896125297933001785398) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 1153040261795479572) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 918826688060915747) (lf 12147925139) (lf 12147925139)) (node (lf 1548461) (lf 7527082322370501181480) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315)) (node (lf 9445854497302812360888) (lf 14497022040) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412490009117514285188) (lf 109962102112320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 918828887084367916) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388489) (lf 16845553686) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 1044943972181082182) (lf 3178765) (lf 3178765))) (node (node (lf 130303739125901) (lf 1080981565829988419) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 9371909855430677545006) (lf 16040845455) (lf 16040845455)) (node (lf 132507192090799) (lf 127552476479496) (lf 132507192090799) (lf 132507192090799)) (lf 3342663))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 1135024762163740707) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783495310) (lf 9372026949020989390894) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735727) (lf 891813890416492552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11437512780695877238806) (lf 1144013269854748702) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 9371864823832450269238) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511271) (lf 8560027923010472411158) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 2080563219) (lf 92369916264488) (lf 2080563219) (lf 2080563219)) (node (lf 4362592303) (lf 7527091329569755938856) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 9150548943038434689100) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 16510287990) (lf 1040507) (lf 1040507))) (node (node (lf 88859811084653856798556166) (lf 112155286855744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1135001672419377196) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 1130534359360454692) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211535) (lf 1044953867785797712) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 1144046255204073539) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728659) (lf 1116991671687970868) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171752) (lf 1153040260990173192) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11610988683) (lf 107214061027358) (lf 11610988683) (lf 11610988683)) (node (lf 9076626847213796245654) (lf 138546787123230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 918844280247222336) (lf 680011) (lf 680011)) (node (lf 136905775440055) (lf 972859988790345750) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5972877333) (lf 1116987276527599660) (lf 5972877333) (lf 5972877333)) (node (lf 175926223028284) (lf 9298059825442386935848) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 9150666042126304673878) (lf 15906676901) (lf 15906676901)) (node (lf 1153060609606975676) (lf 16375513168) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1384489) (lf 139648916504640) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1116987273641721900) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 16846340214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 783720896249823262) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915823764) (lf 9150548929844295155764) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986896947) (lf 101164465651724) (lf 7986896947) (lf 7986896947))) (node (node (lf 25840603750407) (lf 117658683621406) (lf 25840603750407) (lf 25840603750407)) (node (lf 516147) (lf 1080981565829988382) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1135024762163740736) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 882806693040783396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399822) (lf 98966985769012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758963909) (lf 9372062974519473537064) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 2056219) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002361) (lf 972885284000301124) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 128104447385737) (lf 1144024267454660680) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 7379517380278345973806) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 138004682096720) (lf 139104127639725) (lf 139104127639725)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3228023) (lf 10134560903) (lf 10134560903)) (node (lf 103915996881045) (lf 918829986595848222) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1080963973643763766) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 1153040261392826382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 139648916504606) (lf 1543675923) (lf 1543675923)) (node (lf 1126004373065187498) (lf 774711499179786280) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 9371864833728054919240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283625) (lf 127554489745446) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99517413531813) (lf 963870386754863158) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 9150395803058917769260) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820840) (lf 138001058463756) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 140753998643318) (lf 3293443) (lf 3293443))) (node (node (lf 15772016811) (lf 1135019264605519907) (lf 15772016811) (lf 15772016811)) (node (lf 129756131049668) (lf 9150485876150976970798) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298226494919463764140) (lf 82472499068936) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 1144031966183538774) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 819754092523339828) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 963870381587218462) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 9298122883533751631926) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260759) (lf 118757322850326) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838725143) (lf 1134999476013858856) (lf 5838725143) (lf 5838725143)) (node (lf 4228309023) (lf 9297978760649094119464) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1117004865827766348) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 118760409858116) (lf 2056427) (lf 2056427))) (node (node (lf 96218610196615) (lf 117653516083264) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 9150485875051465343020) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 1130531060959739942) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408153) (lf 140753998102608) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 1144050655733727352) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 900818887963639860) (lf 14564352197) (lf 14564352197)) (node (lf 132507192107241) (lf 82472767504396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155205) (lf 100066497314846) (lf 1155205) (lf 1155205)) (node (lf 136901614297269) (lf 109957605818398) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 1117002666804314176) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 7969741127546529169444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 153937533648916) (lf 95661806960675) (lf 153937533648916) (lf 153937533648916)) (node (lf 581699) (lf 8855355982071061905448) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 9372062999808240975958) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902529118) (lf 17181638744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 9372062976718496792620) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930564993069) (lf 1130512371275055172) (lf 59930564993069) (lf 59930564993069)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 11363716799950764785684) (lf 900814488306286622) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254343) (lf 1116991671688233012) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 6051207674188580175886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171595) (lf 10939531294) (lf 1171595) (lf 1171595)) (node (lf 417835) (lf 131948912312350) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 138546787385408) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583256) (lf 7305793448880598712356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 319523) (lf 963869282075697204) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 7527055302971760164908) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 17181925403) (lf 16040911047) (lf 16040911047)) (node (lf 1157564759124410608) (lf 108863999836230) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1044928033423917192) (lf 963882476215304259) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162635) (lf 9297978763947629002798) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823917) (lf 1130533264412213352) (lf 132507057823917) (lf 132507057823917)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 1116988373152940062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 7527172402059630149686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028021) (lf 91269397528596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 8855211866882985787432) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 9298122893429356281928) (lf 1876163) (lf 1876163)) (node (lf 136905641238713) (lf 101166210482214) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229469349) (lf 100062001127478) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 7527091331768779194412) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205353373736) (lf 1130538755796418572) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 1153030369411907652) (lf 3482023) (lf 3482023))) (node (node (lf 11068316684945203691532) (lf 1144026466477916236) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 129756131000460) (lf 9150503890549486485550) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129856897071) (lf 91268592222216) (lf 62129856897071) (lf 62129856897071)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 136347495694403) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513271052884082760) (lf 8855256909476329340980) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17114718383) (lf 1153029265873731592) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217674763) (lf 3539327) (lf 42334217674763) (lf 42334217674763)) (node (lf 135802102669479) (lf 1135007169977434142) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006221000) (lf 1135007169977778230) (lf 136354006221000) (lf 136354006221000)) (node (lf 113038991888536552793096246) (lf 135249997512726) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 819749701120606252) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 963862685005905960) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 9298239989218691383372) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675216444) (lf 118760544075846) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 13087014976) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 9298077842039919706156) (lf 48933703852041) (lf 48933703852041)) (node (lf 9150666052579047833768) (lf 16845930564) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 1144052856904466556) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 7896125296833490157620) (lf 14161584277) (lf 14161584277)) (node (lf 1153054011731837160) (lf 7969732107153134878732) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1679501) (lf 10939269150) (lf 1679501) (lf 1679501)) (node (lf 136351858475188) (lf 1144024264971190302) (lf 136351858475188) (lf 136351858475188)) (node (lf 137453853360330) (lf 112156629106752) (lf 137453853360330) (lf 137453853360330)) (node (lf 135805189939383) (lf 11006509092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 221203) (lf 900827139535339566) (lf 221203) (lf 221203)) (node (lf 1630403) (lf 963862685677174824) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1144046255204073568) (lf 7047274535) (lf 7047274535)) (node (lf 115457101795695841518534718) (lf 130857722298476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716168335525) (lf 109957605818435) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 7527082325669036064814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792429645) (lf 140754334285892) (lf 68726792429645) (lf 68726792429645)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 1080958476085461022) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 9298239976024551850036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867061) (lf 7231862345302922264590) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 131948912074782) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 1117024657037197342) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 1144046255204073536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775554793) (lf 8560181053094384680996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 1116991674574110772) (lf 1466531) (lf 1466531)) (node (lf 12027664485213765386246) (lf 9371729710346070769708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959)) (node (lf 141304291852528) (lf 118759604551760) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1400875) (lf 112156629106755) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 963865983540789294) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 140754334580840) (lf 139104127590605) (lf 139104127590605)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 98960341893150) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 9150485880549023481910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 891813891221798932) (lf 16980549861) (lf 16980549861))) (node (node (lf 3556941843) (lf 900812295390167080) (lf 3556941843) (lf 3556941843)) (node (lf 12685058221) (lf 7895990182247599030312) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1144024264971386952) (lf 1892547) (lf 1892547)) (node (lf 141303956054201) (lf 13154844740) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 125906229436549) (lf 1116992771199623222) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 9150404810258172526636) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1130533258775068692) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 8560262135479863541828) (lf 3211529) (lf 3211529))) (node (node (lf 11068532865973856010252) (lf 117654187327555) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845511) (lf 8855401021365870575662) (lf 16040845511) (lf 16040845511)) (node (lf 13503521126143666995246) (lf 108860778528776) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 138551552344160) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 918833285130879028) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 1153030365385375752) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797121270128132100) (lf 94568939094046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 117653516058654) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 9372026953419035902006) (lf 761883) (lf 761883)) (node (lf 140204444672231) (lf 1044936278686892054) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117659959222418) (lf 963864884029186092) (lf 117659959222418) (lf 117659959222418)) (node (lf 139650796011694) (lf 7527172394363048755240) (lf 139650796011694) (lf 139650796011694)) (node (lf 15638241477) (lf 1080981565830070358) (lf 15638241477) (lf 15638241477)) (node (lf 141304224653501) (lf 14496235600) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486322024707362447522) (lf 136352529055808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147973) (lf 9150548925446248644652) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 16846225512) (lf 15906726091) (lf 15906726091)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 92365419511838) (lf 16308920467) (lf 16308920467)) (node (lf 16443449493) (lf 9298077846437966217268) (lf 16443449493) (lf 16443449493)) (node (lf 140753663541480) (lf 9395896332) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112711552835717) (lf 109964249595934) (lf 112711552835717) (lf 112711552835717)) (node (lf 499763) (lf 1117004865827602462) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 1144026463994478656) (lf 1826911) (lf 1826911)) (node (lf 9150697582724241866934) (lf 130852890460196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12617678988) (lf 95663954616366) (lf 12617678988) (lf 12617678988)) (node (lf 11953832472922519257092) (lf 9371909852132142661672) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798663) (lf 9298276037806919712880) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099734106302) (lf 17181868148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128105521160359) (lf 1117002669690388552) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181279307) (lf 9150395804158429397038) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091627) (lf 140754334302278) (lf 139104396091627) (lf 139104396091627)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3178869) (lf 2617434119) (lf 2617434119)) (node (lf 134702859493557) (lf 810743593928343582) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 900819985864589366) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 9076536752677232869390) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171593) (lf 136352529055774) (lf 1171593) (lf 1171593)) (node (lf 2056383) (lf 1144050653250650142) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098192) (lf 7896125307828606435400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956299961) (lf 9076843009546522525732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 55528894341157) (lf 900819991971561526) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430052551) (lf 7527082324569524437036) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642281) (lf 1130533257969762312) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 17181376592) (lf 3195139) (lf 3195139))) (node (node (lf 11745468587) (lf 1080976073842098252) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1135002771931004974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167116) (lf 140754334695542) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408193))) (node (node (node (lf 11342520455) (lf 3391869) (lf 11342520455) (lf 11342520455)) (node (lf 65424633159703) (lf 98962489376798) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 918834385984782390) (lf 6510288983) (lf 6510288983)) (node (lf 9298276040563618513076) (lf 90170020102166) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 918826693899681832) (lf 12147925125) (lf 12147925125)) (node (lf 16980091053) (lf 810740298346299432) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 9372062992111659581512) (lf 1925283) (lf 1925283)) (node (lf 9445854497302812229816) (lf 15570763880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8412526037914533249156) (lf 109955995164736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 963864884029161516) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 101165137092630) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195149) (lf 140750776565830) (lf 3195149) (lf 3195149))) (node (node (lf 130304812884133) (lf 1080981571400237142) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528134) (lf 1080959575597514798) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735783) (lf 129751499767816) (lf 140203907735783) (lf 140203907735783)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p34780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb40168ff6a1f710f41da50918c2e403a219c07521210fde1fb83f1086612da87cc3f9096d43de19b807508da0dc287ac04b080e0d4280ac4c32029101e1e084b68807100c25684068f0b21e43c2485390d2214a879c03d010d43c62688fb48f9f22343e782d0a1df190c3648696a1db192435c50eb89c20d62874c1531fb1439e84980ca90df1a5c43787b4a1cb1aa415350df8112437a871c6a908e9437e86f90b6a1c30d6486fc0cb21bb1e243fb50db896212b423750c5875a431286cc29902414326258846e87cb0cd402383e48ff71fec8648696a1af11a414c811ea1ab0a6415c425584ba095417350d387821012868c59b0b7942462a4833707464242855d0ab0ff50f961f2835087c70f8c25b50cf899a12da1a1c32d06851fb643d87ed214511de23b87b4a19b1a6428250cb80ae42da437c7db10dd20fe43d883f09cd4326416886c8347054c0d150c78a920e7c862c51f0b29430e2ce85e2a1830a5c0d150bf865a00b41a150bd83ce0b9a827d04f0fd942ee0a7854104fe062285cc14f0a860622806c54b201942de197853f089e0d6a85ac6430d2d42ce3ab8497099e1ce4858c42308f142be2328496a15b3f6c3fa50ab905a1eca854c7f30fd541962a6873920ca429e27d8618a14b40f442350a3865a14541a144778fb61ff41ac4357865e0d5a23ac475095611da850c42308e5427e32485290a091b6613f86d8a13b14fc22a835a8ef720b43bd509b80ce021a154c55300d60dc2153c2a705b60aa284cc51d0dda165284bc51d0dde165236cc14f0db1425601f806b010d424e3d7878990d21e22848c46706e1423e005800902354236004811c8db314dc02f818884eb192436c86be84e309d416a8270a11704d438384c3062e1ccc7cd8144a11313341af846e9fb301dc7ec508789a2181439e4fe3863a3f8a842c12318520bd45ad412385de0bac1768b68823f048c009811ea1071a8c804508182a201140bc507f861241f626290348bd30f0420045e58bd213ac2f2507b910a1ef642e87bca0f3076410c50778a5a060221bc437096d41d6324867e85271924294867e851b0a4c14682e6a0e70c64150507181d60472837c4e909d61862836c5251fa11fce43c87f306b105860a6803103da0582835c10304dd1b0638587090ea51af635e84f50d8118767918f250c3a3c820d2c55503491f6644b82d10fd21f62834c28520cf22443e6c8750f9941962a687390d75418e212864e90c31fd443d8860a0c305540f08022a0bf1ce430c504980ae412282ec0150a09139627084e502c1416e2a18359865e0d6282cc32f00c60d6a82bc23505cd41560a985510a09414e7d38774a0a306f42a880690341413e43d8776a09b3e9c423480d905a2032825d03d100d4126197835900fa1fcc43c8774a08f36943638da6a08b0e641bf8d568c971414386864b096d410e2a28590a0830b443ee888d0f9d21fe18383228ed721fc3b5883109b121ce44186cf0edb1db4439503f85de1c521a0c32d06810d561978354a07b21e43f947158e0a1c52389c7050e2540ee38282f30e2940e6196850d07160d0281bc67b0e4d40d681184d8a0670d1c1f450318e16133c35a8740a05f04d4187810d028940b61839000a05719dc3328504a0531c1c344872ea04f0bd42dd8718a04b136c811c327204320dc41c87e4a03f1c24336872aa03b116c80dc8190f3940661e3870f09a2182c3a182dd0b4d1ca638487270e52192429185048ec3054401f852b04c6070c0bf475f800e1d843af50178e161a643a084ab0c9d405626d873520273e644175011826620cc3c8c8750f21403e18e8744a01b054c14a81bf0345402e2878160a0130c6c39f4435886a12da803c23d05cd401633a8700a00708d4151500185de0c9a7ffc0eb02411d1638587449ffb14b402683508fe320b43f847a590f61e927fdc243056d3fe607682e69fef3f541a1482190aa20827f5c3c107d11e667f587989feb17ac11347738f321dcc41784da9fe715540d14ff182a606927f7c0ef02353fb6075811a9fd722344174fe9820203ec0114fe783be089a7f2cfd709b53f8e38584d10c2e1d0a7f0c1530aae06927efc747199d214621184488f0321a43c047c790d221423b8c7710f8d3f7638487289fb721ec3f64fd98aae068a40ac88d10291eee44087ba9faf3e84418481b9072206a40cc76d1031207e3f6887b103d1cfe385873e9fab1fb443d88489fa7195c17987169fa316742f04fcf90ae18a27e6c7c510ea220a445c1df0445216e2a3858e8b33077c2ed816b0409165e2cb84e90b31215e445888d10ad1dbe3b7885a9f973e6443e4fc9855608ae170822a9f8f05540ab82e69f8b077c10447ab8f5621e43f54fc38e120bfc2ee872a9f83157c3154fbf860a3ea27decfab06453eee0b38fb985ee080a7dbc7df0f8722043e14fb586720cec25b4fb3846a3ec60ef82f705cd3ebe07a812e9f5b1c1432b83230e2a3eae7d087de978f0c1c1828bc69f5308bc1424fa790f21eaa41ec32b06511f9e3b887e68ebb1d7441e84e68f8321743e047bf911a1efa7d2c0eb00453e8e21184469f43220443f4f9f8fba3e7644687989f3722543d0c8390f413e66446888a9f2f0c9c195c88b111a1f72194c32b057a0ca226fc135098a0c240a244dd89be126426e4f95860a0ca27c9c3c707fd) (ReplayFast.packedGroup 6 0x394475b8e8100b23b34043804100763ad4767cebb1d6642a47184ecda27e00ba07ec0fd01e53a1e01990269d0301a44348e81010e010401d8e869d0306f4740402f9ca63ab4766805d1d6e0cbc7288ec9005e42748a9814f0a86416c3fa87f70ffa202c3da8e7f01c2032408681070806062c2a280c51c621d7c0198eb30a3e457c2c983cd0c36105a766c02f22a63ad243dc0e7155a043463840e78226043c545402f9ca63b247288eb701ce038473f8eb51d623ab41978059029e3b5c82d80c90fea1fe43fe810d020e043c41487b50316031475d8e310ebe45640178eb31cd61104760887b0d9a10f475c487b99da3b1436f90b51d85039e7288eb700d621ec0438025008200ec01e8e7f00b23aec7568eb31c6239ac0a7832d0112409c073914890f701ac87a83710a5e069c070887a9d93424c75b909f00d221a476681c1010e01048b08ec89d9b427c03488691d6e3b3c0208ecd010d458637c8496a13f424c84f90291d891d8e3b180caa2bf01048adc51f06a142ae3048402a13f427c8558eb69daf14dc2a18ed6a13f3adc849806b10ba43d41b8915b09e613a4070909f00820d4421e83c107d6125c37b863f027e0bf418085e0a2b701ac42e81cd010e010484f50939d6e456c035885d21253b2676483751d8d4576319858ea2b73ae41be8eb4a1db151c36b90ec8ec71e243b15159806614d481390ad06b542a601990270a6a42a2743ce2d1d0e3a14741853500ba00cc85490268adf202c3f7456d86a214a422344e18ade13842b651579c5a114471b51558a4a44828a9c06b10b945461e280929f930c647e4514f8ece1eca8a6c3d506811e1e3c387891fb61fdc875d0eb0681452e3768448a2931d6c3f54e5180ce3944005811ca28f103c59240c980ba416c3fb878901920224718514580ce04728a1cfd522713b4e76383d51c653b3e7698ed707163b3a8a0d1390a1a00dc424913b9fb60d0a728c067010e394484ec1c91d613946033808701c2427489d8e51227f06f47584e51834e3ad47568e51206e39ac13b8ffe9ca339441978e531d5a38c40a7905b206e022401787fd04ee1da40728120a2770dc443490f50a5e44ea89ecf9d028944ee0d3887b9ca63ab475f8e3100b621ea84eceb721563adc033808710d2424c84e81cc901b203442751398a1a15a287ac54f06e13b360de8ecd06fe3b22855ceb506fe3aea84fcebb07163aca84ec4970562047a849ceb9072a3aea81bd05b215642e2814c6f3092d409e1ea90389da70dfc1ba8ed2a01714941a84fd3805e1d7a446c4ab0962100243ac8751d712206052802290f7022410a88798196424c0c34875889e3b0a435c551034121a62ab837090bb15241b84855866a43d2422c70f096d210e19a909e90830cbc84e4839829a402a41bc705204d20b638490369057131c8144141826a05020a3c135028d1c6e382871a82cb05340b24163829a058a19ec32d06790cfe196833e868b0cb41a24149826a05220a2c1350289050e09a81428317053c0c5435b865e0d6a0c3c14f030d1cc638387308e6f1c1c39b47338e0e1cca397c7070e5d1fa63828fd28e2f1c1438b435d865e0d7238cc7050e311cd638387348f471fa43d147978fd21e5a408c8391021201641c88368fb720e4402479590721e523b4c7db0ed11e2e3ed878a8faf20b43eb4767905a1d9a3c1c82d0f05200e42e88028f6f21743db47c590ea1f12407c881101d1d964408764900322044004813911a204a3e4c88d0f911f5642a87d490532154435480b90d2202a3bfc87b0efd1d6e43c875a89cf211427348279086139a412c84109cd12a641584a89047209c2544813904612a2408c8290951203e41284a88843204c21047d7902210823eac80f08410b463eb82d08fa71f4c16847d18faa0b423b2c7d105a1001e3b280068ec71d8c003475b8eb6001a3b3c767000d1da63b48006a26f13ec2f050b980c642e2865c385219541de0a89076a0a3054c82850638e1a418a0b0c51302c1421e3859086a0b7018c82d464f8e1a193a0f4c15503d11cf6385873c8e831c2c3a047438e161d0a0d0c1530341067e0a9819e830305440c0417f82a205fa0bdc15102f505f60a8817c833b054c0ce45a78e1e169a393c7090e4d1c9638487248e471c243914371866e0dc2120c157048105e60a881788e571c243954351866a0d427f9c0731fe542462689090a1ef154c87b500d80e64032818c31b20613f8603b8fe09ffb0cd47fe4e5180ba018c728513585c20b741515133884611ba3c2c7850fd544c63ab866d0ea944660de8fd8841711b42a9829904e9062629b814f22320622103c20705ae082a897c6090c7544b604480caa257182431f42a9874a0cdc23282a8a25316742ef43e58a4a0f927d9c3191f65449e06f8402a24b01a40de90c08f6b1f6c3da512385160b9a890c3c107d544262a69108a09b41342b4511f8b3a3e4a23bc53508ed4476226811ea237133c8075119a09a15aa7f9c153053e3fca852d0a50ad1445e2588478a22b13342395113841a032a888c6f7057143060a990c0a2070cbc881510f829e08540c3510d805a01f2885c14f0311442639c86b8834b01cc0a9829f0349441e29a83589fb3054c7ec510581ae008a881c45106b5440613282ba9fb30a547ec50c18aaa430287fc59f096d43f614a811e9fef)) (q (ReplayFast.packedGroup 6 0x21da8e9c3c9019e024a8e8c6ad0d66473e2e785c30a09467e263919ea39b0c2c39951af8cae46ba8e5c81b08b5470e05891c2a38f077c06a8617238d47260ef91c7863a089a8e2c5f10e69470e0538022a38308d413751bf895a0faa8decfbd0e2d46ee34091b9820a0a9a8dbc4cb230146d62d891b3864646c67d587188fb71f6c1ed5067850a419c39951af845e3f328d6c18305053f361798fcd0e2d46ae3e6879ca35315440cf51a78c0e0c74111806f044d46967cc8734a34708ec21380f29dcf06a477351a18fce21da8cfc6890e654676293817ea337108c238519986d214128cbc06f00453f3e2f88fcea32b221c40284d4a327070c7684fcf9f9e1cd283dd07b03e11cde3838695045e1cda8c8c315062e29928c7c3170e663e6c0a3518d8d161a546934fcd9f9a093a8c5cfa10fd1462613982e10409461e211844291233ff422147d98eda224239bc7d90e6d10c621884b6a30b1a54399518382260a128c0c31122ff1a2c399517d848e1f3a40dc81b11291f6e3ed8886a2f714ac0bd5179910645de3b686d2a2eb080c8b9c1e30bbd45c6221804b8096402a8b7c04902f145b60828681054945ae0c68220a2d314840bd400982f605e427480090341459e290803f02f9454e1d391529f4b01b47d251658a86061a8b1c0ed048116962d282e68f0f01bc3c347d18a6e015443a910b045e0c3410c87c10fa1138e03784e28f731f3c3dc81f4a2c301140be4ffb9ff6058a881c049220538ae28c8e2aa2bb0114071515980e60a540d15157809214ac134817ea29b01f489dd13b0eed45263ef83248b4b16940f45143804e014403e513f804e01f2230c46108be12da889c21510e939462988e5090470f744018822a0a3147c82850f987e643e2881c1c50a420986130817ea1eb14641a050eb8a324532870c53b004e412286fc3c30b4d437611a82a4a19f14f402a821500fa414c0c350b58a76412284fcfdb067d41461cf8350a053155c0d04edf875e00fc0e3909a9db714ac0bf4ed5846a0c641524ed1807e021a767c069010d3a16290817c9d07108c8674e8188a20df41ad4e6d8a8a457272ac03f040d38ee296817e9c730b741044e378a5a05f271ac03f02f138ce26690d29c5b1e940b14e2b80720d0a43ac537035a061a3c4c7cb05091e1e10f87858aa23fc2271c21f10d50d5e8a18e868197018488140c98cbe1412017ce530192138c0e0806901c2152c0d0820d005e0eb41d383af06e63adc740805d0f0a21d40658e3701120f540198786819701a40e0854b03420834070887500ba38d48ab8e2d06ae1fd43fb8fdb0f12032c09380031c56428c71d8e330dde440271ac05d011200cc0658e850f1211443fb835690eb017443a902921ba0d5a3c2ce8100ba3adc06484e3038201a4070854b0342083401783ad075e0dcc8068ff30f0a38dc76d80890a7e43823c2ce351c6601743c24e3580ba38d486f8ed490eb3b442288e8289c7032401783731cda0d4c02e909f224a03842718edf1c7214fc04483590fee1e24065820d20a2100a271ceb71cda01740178373213e032407084e307563b3a271ceb700ba0dcc29a83590fee1e240de80e1224a42d402e853506b240f442387f910521fdc3c480691d72395443a8ec31c62159404484e301961a5c1068277033942d684e8e3120a2022488941fd83fa168476350a580660f5485250a989b2203c41850a5882e20244038fdb207a43aa3c2c08900660f543c2509f9d7639b4017805d019201a41b9853506b21fdc3c4909f0aa2021407081a1041a032c0448e32a13f0d4c201509d8c423afa736ce6d1d69424e11e90629cdb00bc1d080e11d7639b475b50299d0638d402c912c9cdb3acc71880891d0e00cc1ea8e6ca04f079c2824fd3844e0b840f2802301e63b5e25584b108093b4e40384169d9b13cc2ef4ec98b4a3b1e04681e89cab1b2c75891251d8503260648e529c9f122476340c981923ab2072c0e11c610326740802f06e6039473f8e4f075a3acc070905b0fea053c02e832f019238c40448033020e1d7a727c02f06e63a0475b805d1c9e3ae41d580e11d9d393e01783731d023adc75d835301ca39fc23d83b11caa1b2c3668ec31d82393c7624e5588a20dcc82d805d0ff220842a1848d1d623b141b9903d108e395475e87f70f12038471880890196085475f859d0c623b2469385650dd6142c7604ec98c3614943fa877f081e02840f583470bc5039682d87f5029e0174197806701c238c40449071023a39ac0728fd29d8f11fc6934e819d6e00bc75a83a7074203847598e3107aa02240198ebb1d0e39b63f787810139397e28d85909cbb0f4c81c4e5b8ade105a72cc3c107cd395e18d82e69cab142431185649c9f393c2014e5186b218848524e4f8c921b548844e29878240ca017ceb71ca23b24017806910d23a047278e5900c23b1c0438025008200ec01e8e571c520f547668e5b0a9639b484c8e551cba449428a8e5f068a42b44204ecd80c242a2763c1bd1ca93a0675b8e511d9200bc03488691d0207040438025008200ec2a581a1041a3a1401e8e6d20523b1c37c85970b2a146c304863c9d8f01641068eb71d8e38cc76980890f0b032c3c2833e9cdb152c0e08e6d212e112a736ce6d024e3b2a742ce851d0638b402e808907aa1e1e3c380ca9d0300bc03488691d92) (q (ReplayFast.packedGroup 6 0xf1c2d35339846e008a99bc6730df94cd61008272a6671e4409853118d664c42996c223265a089a813cfc7204e0b9a998c309060a2a42993c307264d4cbe0c18286a65b01bc0d1532b9c6e09ca8e8c60509a20c6c8e88744a65346ac1435327860a2f2a992c10304e54c8e11c82e6a6430cd419b83b0a63f13b427486be8f4f1f1c3d3527d867249f298ed28d205d4c6e1a383e6811f023c0f4531982e2081a98bc25305cd4c56081813ea627184c28253118d5a1412987c21503654c363a58fe2a6171a8c8485309860a3ef2983c7e706494c1630393038b1618ea980c2fd0182082297fc0c122414bf60ca81cca5f704542648144a5670bdc0b392b304e547d62d891f4a5eb125408192f4a5f305bc0ea52f78bd6085a97ac34708954bce1b18402a5e30be493852ef8a0a4ba40cc82a2a5db05bc28252eb82b207ca974c69d0d4e1412973c5fb0c021412972c4cd08094a6e1af84748bfb17f43018504a5330c547e750a586ea429280ac707202921e602d88788a1314dc284524f85de493a728c37f1ca10d5e1c58356a4e319d493851c5862a47128aac3c122a9494e285929aa227145c94c4e818992494a030c0611d0143ae02a9112806300c487547d786661f5a3eac3330fa910861998420a5af132c96b51858622461295ac2fb25694ac626892b0a1eb00e487a516580c64592971c06720e1478e17a91e2908301844204fad85de3eb271bc04d1c6d459e0e39166a2bf0eb48af486980ee21a283bc04d20ed4b8618b8f9d1f32132c96b81450d02041423952df8972103c26d51eda3da07ba96ec2010a4e05fc96dc101027d49c611a810324e14b6644487e720594b5e18b8732a0e706348395185898e4612904c4c706161a249048328a5ab3c7c0948e8ca5a7130c26c52d1820619d42235155a2aa0fa2967c1910c06222a966d19525971d647f152c985ee4b1e05a813ea54f162495352c5821a137a80ed01d02894b0e7cc87350e62129413c87cea58313240878144a57f11fc26e52bd89b24aee8098732a2d70c648b552b986163f3a95bc49b09320c2c34491cb0e654ad63378724a5670b8416a81670409465e11182270116465a958c6110d3e1cf2957c5dd1fb94ab630585048ee71dcc0a352ab8b5218f2954c31d0c0e1cfa866c69f21994a9e05a82fd02ce0acc7dd81d505c201fc041826b01f241821f0c3e1096d0a26291926a850f0a24163828690eb015443a52a5a2a613341d3915f0846101a951c3c11d054a862a386e10b294a7e2458489090633a294ec4650d794a6e29986c70ad54a661248162a52b3f6c94a504da09a061a49bc9370c2e27223bbc02d0eed417600b905ca52f035411052958a1a0d027f2cfe50e3108060228200a4f7146c37a927a8403149c100817ca50f0194943529386e60d0a89dc37322751de604e87810ef121e610a853d10f14a4626581468adf15bc1a045098a1206b42b4528f8aca3f54743528d9f3e0c92945c6f1092d40a603b9028a5131ef43f1528780d61002942c4cb236e3e6c817528381a6038a870c38121c14a0628d8592a4ff1a84237435d8a860d7293ec33707fd027e1ea809ea4f718d42c8409f86ea00cc20b90a5101200143bf809ea4f3035407152778cbe193a0ddc1bb0b2149d610185e4a31f132c8c7527382a2008a938c2af04dd49060249240a4df1994327526d89f6179a935c59d20a949a629986cb0ad5499e0b88202a4cb3a1c3f7880b07aa0e2c20b52638cda1c9a84fc4f30bcd1dde03e909f0eed49861c09048a4bf14ac224416582ca496c3d442c1898a0b0292ec54b0341496e3f883448fe70dcc3f95259810a162c1da5053a0a601f292bc3090649495604281ce8fdb1fb43bb5253821e050a416c2fb105917362e085cd0a09494629285230885493e25d91b2a49b1d348f0524b8e9a0c0490e8fdd0cbe48f2924c7cd0fc1491e38785a38b4612da922c15502a60882921c423091e1112920c269243148fe0f28226a47b172c2df8504a477199c33c8504a473130c8bf901309b148de26084c3199145fe188917ea46b1e6426e52338ae60d941d85231817a04fa917c4b1095a11ca160c14703ef1e6426c41f383ee0b040f9522d9f323e7418b91fb028e17ac0618408a22f133488b8408a457108c266835f091e422423892298d02041484552278986131455452259ee6388c1bd8f7ca4470634112522181a60dac201521f8bce18ea90ec3010e4d486e17691e4a43314ac0c052178c2e089290ac31d04531a842678740844b08a416e8224a42703543048226a4231d2c3509086a32b1a8484848378972465441b520f8ba20f9a905c607241548362908180a4170c743a1520986561cca903c09507b9067e2aa819ea40b12ec3f45203885603ca900c06f033947fe8748402a3fb17c48fdc31709961cd28fcc22f05011dc63b886d29e0b3c0438e8f04a3ef0bc40ad825081270f2404950a789ea429a8fac4bd0e3147ce14a80731fd947c636787d90e653fd60618ff482f7149c0bd51ef8d461d028f6c2cf049947ae2f88730a3d3076443e88850f7e1ef43b7821703e206ac31351e78a56149c395517f898645fa8f2c1d903e9478e2dd84bd0e3547861808fdca3bf12f441b51dd8e96181c84151db858e093a8ecc60901aa10128ebc36d0805430e29190c2a3ab17ac39a47718ee2) (ReplayFast.packedGroup 6 0x192435d46598bae19ac391465386364ec2064cfdd0e4e17142eb80c889cf194c32c84e6a977152428254b98ba24482a23c18d1f9145961709446a29f018c8a79164a69f0c6c9a754b78c12488a90cc03f243152d61518183042d46b634091aca0d30c4434a9069230952ce10194a58a4e529214dc29b044152c611d82e6a95f081402294ad8a4205faa55c23d2953198483154a79f3a4a42a52c03f02fd4e167ce8f99270a0b847fa48778f2e21dc36854a38a42081aa50d463096240ca7dfcfbf293f4924190549d8fbe4ed27fac3171fe94bee18792faa9373e6434091cc9c77013471d51ab822a132414291ab0289526628e867ea92f19c4282549584120814a49c0451db5524619d83350885523ea478d3b0d1a3492a47c68b0d2a3482a46c3690ab15066a0c87dca9170bb40f853138c1a4c4aa44c58b03a9521e09c9334a90b167c204548385f64d14395548184de0124136547f82720804138547d89960c5c0a2547b85f619ec3955291862e4a42a3cc3ed09621122a3bc3251f3e4f02a3ac60921a54cae17c810326561122a39c5bb1a1951c61e08617080951be0f280ab81564542a36c481198151ae04a9464a8d30d7c9dcc4cd2771519e089810d1589519607a813ea3ff17ac06182248d7f47fc11244fb89f613cc35f5463868e1112a30c5230bc105de07f817704e1517e2aa81d2a8bb3e5c39a54478e72511aa2dc1e5012551660aa8153044550fe882943ea8af1dbc3135455878e3a0aa29c4cf0e8951467808eb103da38f2a27c2f9262a50a60819428a89b09aca13817ca8972dcc5d59285174d51260c88224a17b1c3c85e5447843a0a8a307c60f0c2a1412a22c423091e0d1c22154438a361644a20c4f30bc150fe112923f032e008a13dc31109964b5c13d8144a6471c34991543d80860114138543b8aa2068aa1cc66f0e8e48729b3c2f926cd460e3469182a86f108c2248447091e0f92a1ac32b28670bb4193506b8cf641aa97bc18325ed50c63ce8791025d50be0a8815704d946662028403078e4662a16c9d513b2008aa15c67520d550a6a13916104d549c69388752a70b132c18b8f9d1f324e128f7c31b23dd509e135852b04dd50963408478824301d4090542384da0b9c0ac81d703e14bb6081906b04e208e4976534584da149c9a25421839a07540348ff0a7930be49e4541f8ba21caaa0ed19f112a1e84960541b8e124a8aa0ccf9925ad4b0e18a87bf2585505e1858326a6170c347cc87c926161f3a7d1c4911f45505635182a4a1eb0f4c87a54138aba18b2a08c4990e69503e339866325cd50362a986baa8171624320408f811e0b9aa04c4b308894ff6082812ea03b132480e4ee78c164ff26f7cdef1d763b9c6fe4def9bde06b40d78eaca80f0bdc1038269027d417682e8ff0a3d70c348f5540581c2500e7018eed03523b126f7cdeb035637ba9e9c2f702e24f4aa00c5510c314ffe26887430e82182c98853fd8c2248ea9c4c681020a4e229fdd28519994fe62f591faa6674ccc3ce53f786c2100a9fac4290d36198c9a3533ba39e4cec2825387862e132c9c391faa7e70de470c4f9b862e3e6a9f8ce0327df39d40928e98a7db21f49f5cf9923094fa63198402a7cf0f0420453e58aea14129f1c35f27c313341ff53df85c2080a9eec5eb08054ab626892b1255a1d0a9edc4c9062e461408a9386a7b30c548cf425984b20b9a9ebc2f702e203fc13553d5846a1a8c15153d38076080a9e8d1fb112a1e849e04f9b83be088444580c30bd63e6c94853cf86e615aa3c2c0690f093e6e7cd91faa79b131c8e251d5a3aa08929e5c10d05094f2604a9314a6cb0ab417b8167046a4d929e3c60526d54f16266831b0d6a4eba9e1c31b27294ede8d493b6a783132c81753bf897a0f5c38c53bd80e6445a9ddc49108464b429dcc88d08e14ede7f0920108054e9e11a93791f661c349d353b5860a0c929c6d38d192d4ece1778716a7631ad43a253af8c0a1d129d6c66f0e9a48729d5c18304494ea62528732a56b174c3a692b4a3d71a2c8f5530ba6161cc29d3c2351f660c6438792eea74b133443453a382ce081a9d0c58707714e7e309900ea73b19cc0b78270a7371754103521ba4360bb43dd9148a3af1854011910523ad4e667da8728a72f1c2c3848d3ca72b18149b653938e923f8a9c8c4d121a54e3e2e88fdca71b2d0c0c28c02a7170d7c2015389a5ae4e1e7cd8144a70b4b5c8b68144a707162431c538182ae4ce29bfc19911153fd68fd8ff525214df61ec8f44a6f71c3c0f182e6a6f30bdc0b9867304d94dde0618e32a5874b0c10b53758bd618ea9a7c6a3269d4dce2d981d903e14dc6060813ea6df198c137536d89a21d0a9b5c74b21054c2e167821105054b2e98592caa6d33e8438c510581b244127d8c2371f614d9e07f9230a6cb040c1355363868e490a9b0c07303414cf607c80ff00454cde18d82350b0e1d2c99e90830d464cdc81885f90bfe0a8c152905d20aa008408e535f9f3e05029aec30926b74a349605359868e0fba9abce37089541ae17c906aa6ab0c1c1848a6aa6a719f4282529b89264a6a9a8c113025d4d3e2688740a69b044c750534b85c20b5c81353499912043c54853478472193a9a2c26d04de01240be53438ede1f8a9a0c921124a141299fc5b317254cf611c8663202d446e350911aa677)))) (q (q (ReplayFast.packedGroup 6 0x37bc12d8d9f1aa656b60d68d8cab570c2c80a55a9895e12d41ff55a7897612e4599527d899a49f2ad2c2e1046a4cb2ad1cfe103a54c5617c9314ab4351ec3a940fd884e03f2ab9c2392ae515661b08558ab3f0e4c7b8559d8ba651eaacdd38104d93a9e7108ea7024a39eaaccc1550409565e8ef8a70ab2b0bbca0b55939aa656460948d7cab1f0be4ac6d33d027d562e18b82c0ab131224671558785661d4aac2c2ed14b52bce345869519892bae18591bc95cb0bec91d872a94732b945798aeb27b628e295ec4c32579560e75c8ee5035237ea936c4ed24d9560617c938104de09b40a8933caaff2cd458394cb165555f622284470cfa0d420d2c1a508dd55ee1898df083a305440a981d0aaf30b6c139518982a24622138cffd04e155de5298acb0b762ae2059c0b3004503f611b80fca13f13c427f85e683ef13a484f4143898a07dc0a155738cd2418a9bed37d1eb555be8ef8cc6a62f047c079518982a6072a864c31317a93bc67bd8f87070e388276cc2f723113abe86483fe9caf1e640a24df1898a07dc0a2425b84b64c5a6f6c70b046a395a0d7ced91bda06ac0d78df09bdb37b40d68eae9db33b6471281a91de155b62988568aabb0ae413655578c0a13449e2831b06e21acc3a252739dc237cc0d68efea43f12ec25c8ac0811b13443858fb505f24c54081808d0e921d2c302956921a602bc07080b5014a101420184b1078e487caab955d092e4884232846724e61d12aaec39d074655b2aabc605243e11ec26882b92ade125c910846508ce403c3a28fe105b60c0c079802302a2555c0e784c50ab65574ab983252aeb0bb41778928aae724644c289a112fa55c62058836aabb05443f087e50eda2014aae84dd13c2102c4df556f873a162cab6c4490c7619f42f3521f888a111c8288529243d55ae25d93b2a4e70b6c13580f324e555a617c80dd2629559e25d84b9197955967ce902eaac70be499ccfc726720b9aab0c13901c5557e40284daaabb1b4c36886510d0209cc16d87449e570854795555b8baa4bfa8dec2ef23794cae183932aaab30c4c1878bc4aaaf2304470889f116e55562dd924eaaa73e848ef5551898a0c243b941f9860e0bb40ec943303f240d2aa7d28d028d4d4e18982c0a6570c1453041f98fba128c25287ce811b0be430284d10e1608d418d82e71f8e1d1435686b3262a03740fc84d10c0a1014268870b1f6a0be418d823505ce4c5404686050e8a3f1c25883c7262207a433e9223265507e69bd82f902064c540fc8fb526a609caaa6c80509b94b5696a8df8aa97122436855498ab618eaaa3cefd1be604ac738554588fe12246624ff59f323e740ef83191fe9083e1898135041d525e3309496aa8702e41f55413881a504aaa0c405096e10943075019860e132caa040c9a562134406485c520315506175953f9f2e471232cc30b06122b52064c0c90cb20b4c3a05531821e120c1899530aa7b0c4c9605457a8ae224a861d21d21864782a9dc5230bc554e63dd81f0aa6f02540715535a0561c9a30ac1990c2a0892a99c483021e54c6a1892c0aa5f47147e591f4aa5b1944393420f9f3a1f243e78141041e0a0294bc18d252d54ae7e58718aa530d2c2215467832a074a9a4d4672691549e1879510aa4b14ac33f516b8562063489a916aa73b149c0c045a5803208ec2d2429d85664e72077c29d01dd3efe1828fbeaa47055c00f8015023a0aaa335c5d90cd61c92326c2d30e4d03be07782418c9a09028d5c30f235551e60ad8b18a70b3e5c8c253719f5621fa3ecc7d90da141a608a9068a5b70bf49b8517b85763c2205dc2fd01764b6a8b7c319270942068bd817b210241dc8b79478aa1316cca845521842a3bb2a8fc2b71e115476175824ea7531334970530b9f321c1c9d4930aaa370bac19354c785de1c628c0cf99298e12948c055198d3610a423755178d361a948e7464b8aa6192aa8ac6810d9d544e9e0868b2a231e743e693caaa1f0c3c18b8c98aa1b07641788764aa1712f43f455098cae1c52980c5d526014f2e11793ca8e370bcc38d550789d2149ca105505820a3f22a6ec4a3205d51ce95185e2a83b0c5ca0e5389817604fa99fc30124c541ce18c818d062e132c839938905454abea6e8c52848f1eec3b2824703e13f467e8859d299949269248d11175216d469a5249a49216c499f5249a8e62e92141c2ff255d05a61178305276a492414140bf82d202faa81c2ff0cbe1c9aa80c2ff05cd53fe0bf8206a9fb0ac4151416b82d6081a9f2c57f27c953ee101859d29f3149c2ef54f786361344a74860b0e8953d62e385d9262153ce35094c8a9e31a8c3a254ef82b216a410354ed8ab601e40e754eb89064d42a74c4d10a0a4c443088744a9cf04946f940bf817e080aa0cc68b2831539607a824aa8ef0c5ca3b54e3847a0a8aa70c18d06323e6a445c18d0632222aa2ec30b28b910b6216864ea9bf1c3411f82e6a9bb313c9428c14a9b73e747cc8ff4a9b317ac39754d785d6505aa63c22f298d53561af83b8a9a70bcc8fa54d18caa20faa67c15102a60732a5ac2cf045a52d2a66c4e90c31532e0899068a993124485054c78e0e1a2c98554a7a94e1f72a62c47b27f9530e3ee8f99233d1e563ca8894a29f0cbc8a754c1860a0c2c64c54bf821e04ba32cc659219948660e6921903a552f62648d24a763) (ReplayFast.packedGroup 6 0x12bc3848151066a14b487595e30c96369c9298da504c654943758da8abc743ac6da80551b323944aef8da49ca3142c9298da70a9a368c7288d9aabbf110421d8d7302563672875cdb500aa211c81e90eb1b46153c8838d98a1d743ac6b8884f0ef6015403e802701ba3592a5dc6f70c8136f66de83811b8536fe6ca81c51b3d35866b08dbea17f1c3c3868337297536de2868393217d358e01380291ac50f661ec83408d8711943614d619b6e0dec6b04db3abbe356c6dd837b1b65577eaef8d55070a36baaefc3770722355a0e1c1c31b29576e6d195d98c42366aae4c6211b3256fe2a78da29b6b1c3c3868151066a14b4282456f9b7a36d41bd8d5c883b0f4c288856f083956de20785b11fc956d629b856aab5f151431985928b7b187c2cd81ed0b79413629b904cab370c24175822f0642083c3ee429b85c20a6aac6c30b09764d5aabfc5f12029524e18484c520493e160869431205d059628c81649eeb098ca4947af80ce43ca3c0c7810f5d3dbe13b90b88f571eac7bf8f6f07123e123d5cf750f563de27bac35306fa3dd282cc54320b13e2e7a783771e893dd67ba83771efd1eae1ba8f8a868b0d143d5818aaae31b6c3718f08aabf03041f64c7198e21aa43518cf098e331c43508c7aaa9b3e5c8e654cb8986557c8e654a7898a136c80992d6a90f056c758545b8962110a95dc4c32575068603481a0a87b02e4103542f89121372a07c10d061e37c287fd2510bbe1c3c87f53d5845e532a9d0d4a706514e0626182ef061640929abc2ef24e3408c969487390e64eca8d8c2ef0b6646c4a1950df8cde56d284fc6290ede20d282ec5d1249903263a380c89e230c94785d54d0fc92bee18e873e95cf15d431d4a3989ba4084a0b48f58b8a437a2ebc5d70cee1caa23ec317233d0d8e260847d09b1094e037925c82930c5c0a44237ab6e100a0fcc315257907467888393070e3c2a0d7c7e7065105de0bb808d04a61d3437586f50dee417498a80b5016e029405782b3055e0be409c935704e6055c1168237035e4e841b19321004506be30491a90bd64eecae981af1bde23d4abf8a39287a0bb419287dd0fbe3e747cc8fa10e6a576c8ef8ae0835f06bcad381d115ce28e40fc8afaa0bb05dc12986f70dea0acc375874d0c764c5405a80af014a02dc100909f2bce034c82e4253811a1d4c129863528f5094e046875304a618c4a3d4253811a1d4c36081770c761c7498a9271014a02bc17c80dd0272100c19b825304e6073c03b938084a70ab40db8253044a07f4ae453378892111c1ce83e4a5f30abc9ea52f5855e4cda889c67525e919ae17f866a885b00d488940d781ae516a11fc23f085949160158eb68fa306b43e84fd3a48a3f4a8cbd459232d47b617891eca45b132c916473786221cda7f2c4bb1fc949c631d82f9057208d4a43505dabca2f2617c933d270209ca0bbc17715eb02d498a4177a85e18c4a3d817683a32bd48d24177a85e18cc046817703a607443c3827185f249c20e8d42f0c6605dc97c81d1011a038c17c81390ea62f2419b942f0c6605dc97c82f901c604e4046875303a6223413892d09793503c973823904dd09c631986310dd21b741379347046a41720bbc08d0ea650bc31982711792034c06783fb07720ed417c86e9066a38dc0bb959a979309c40468753285e18cc07195df05f20294a1495af066e0d8c9c04af586160c5457a4271aad202343a9942f0c02182431980e32bbe09c419b902924e60be405280b72852569c11a8239270201d41b586c3179240128d2c4c3234a1362589c4672b8523d62438b1284e350bc046875301c6182431985eb111a0be409c80b72852055c11a91a924e6569c47a940f04e13abe2668eae9793574c3a9847b0dba1364153882f10763e747cc87e7065257648178bc92a7a318aa1ec30b060e0c145e84ae7963a2c6c5738b13162a130cab8542fabc650f4a3d82fb066e1c74a1795bf01a6033c06e958cab7f0bec38e942f0c6a0cdc76b80e3027256fc1378553047248f25e4d02f178a57345e455eb816e4c52a1ec08d0ea650f4af4d5692bcf3b5c96855e589de13f42f355e3aad2100a4e1c9c3139222fca0e89b2abc3384c1c58e24a8ff122423f8b9e9e57122452c4ee59e563b92a1ed569011a50f431a86f32b4150f6201833701c618ecaf086e9287a51fc05281d300ee5602af0c63b08060cdc04695e103a2074c2ab87530b7e1c7497655e18c76038c04687530e3a51faaefc00f001a503ca1e55dd85a60a9247ac8fb1202102c47a55dba3f62c4497d8b3eabb32a7caebca89230a2aa24b1c9b312c627249ed88bea6d30bbc9b455d59bf206a477155d3898613142608accaba312bc20055cf887609baae6c3092581572e4348402ab930c7c17355c7895e12d420255c5899a11c2ae1c07506e1570672b84daab7f0be419b85cb0b7e1c74a3f942f268e074cadec5570a0956ee22384450cfa011c1a855b98912121c67f55b7a5ca0dc27f9cff308dd3c6670283791c0d3c46788837b1e313d4e7a4837b1ea54cee28281e3267537f66fe8df506f237da138c271089156d617d872aaabf557c44a52bba576136a82ec63b225e18042fd905ca34b46944175481898647320bbc2f9001a52040bb823925cd56ce26e95b1a0420ca247ac8f52b56244aaccc1512b3156be24a83b884b7)) (q (ReplayFast.packedGroup 6 0x2cd42a983410a2a186cab645538a1a06b402e809f00ca16ac6c8853700aa56d488582770d16154c79c45ab835a0174032815121d614ac6ec92531e7211dc6d645739ac201940e18b1f035b0174361809f02a2367c6d081ad0a4e43ac6c6409f813e017602e8d98813f354c04f8d548a2b0cdc387870d02a2149cadf8504813f01ac01f81c3013d1446035809f874a021a02ecd9b06a61c3c25a84af0e1636bc02e8545013e18641ecc0d50801027e3198da880bb365c0e1805d07a60f5404f8dcf040235a204fcdaf1b2e01741ea83d880bb367c6b0805d068236bc6cb835300ca070c19e84e3013e3a1c3f587ef207a202c82d84170c46364202ecd9f1b5e01741ecc353096a12bc200809f8386138c6b28d8d013e06b406d8d5280bb36bc6cb809f0ae6190430d805d00ca070c3868da11b3e35c428883d90a2a138c3f586c51b1a40f40d690591aa6365422687612212411a2b9cdaf0c6236a228ac5350a1a4a3a02ec05d21490d06387870929f10cf625a95d081cf1514ad4409f9b2e3584197806503861c3c38687090e1605440738037013e144419e85210a2a0f4c58f8b33120223f459a83410a0a1fac29785770a8a151c2b98b31165e187c2d58ddd0d061d7228ac0e701ea1454a04864b1b55145607a8d56867b039c07a84b324be027c28880e7006e3584197806503861c3c38687090e16054419e85151b860f4c599890111fa2cd41a08b2f0b5614143f5861f0a5e3e9c6e8875d20aa15346c78dd50d2242e228ac33d013e35840e18d9b07a6188c597433d81ce019430d833d0c36027c28880e7006e35841a9806503861c340a88dc307a62c7c4808341076a1fbc01f87c702fa07ac86892e71ba1027e0738d6100ca1c3c384809f1b8a149c2ef861b1ad6370c19ec5352281027e07380f52812039c07a8d6106a601940e1870f096a1c3425784b302a21124295833d0dca145404f8b1f092a2cc204fc4af096a0d4c04f83fe91f712545a0409f82a212bc38684b50e1e070c03283530a561b9428a864b0802138c04f849511f5027e0e182df0e160b8c04f8b3b168e1a0434a82a3161923ee47d8b2325ce451a372c48f11f62c7c5918505081e2c9430083fe8a2b192c295835303861c3c25a870d095e0b7c38582e3013e1a0428a8905167e1a2c58482a320aa0ffa28ac6810e1e1c3416f870b05c61a24346891316220a8c1abd0552b51027e29581c30e1e1c241ab82010bbe179c30d81eb0a2a027c6b745158e1643b46cf43578e16373c8768f38867b1c3c38485352282186c2ef8da081cf358403281c30e121c2c2598d7522ae110c6cd80e700660f5458f8901166a0cfc24a848f0fd63f6c5988b2b1f4e212434485150dca0cf429a83570c361d3c6d446e58e1e1c3438481510a4214142a385730bbe3ce228ac0651aa236c419ec70b1baa1b9435e8f6f1b1d039e6cd81c31aea455c25984431ac2019438687090e16039c28a8b050b520f4c58f8b35067a12542478fdb16622cac42486891aa2375c6ea874f221218ea6a8c5350c4644e2582c1c3160a09842938da0960b070c6d682011acd145628685151ba5039e0e1915706a636c40738d511abe080428a8dd881cf440c2908065038612bc16f870b05c612cc1d78edf16524a8423c82a516422c1407386951b01357e03281c31aa208046b68d5e9b63148403281c30e1e1c34384870b02a20f4c58f8901166a1254247850516622cac2a385730d121d3c6ef4d6d80ae00b48a643d980660f626b5c6351b91354629080650e1e1c246a88d6b005a177c31790b51ad936be1a995a89aeb12cc22494090c9635d26adc5872641356637b86c08d771c343858555052e1aea6abc4b30891098602482609aab355425984429aab070c8ab940880cb0dcc0328d5b1ffa355c6aa838106f636c26aacd5906ea35526abc06506e6356c7fe8e511aae36bc1c68db89ac3070c25a83e904020f9a6add0451b7a070c024852102fa02e40328e511ab636cc6de81c306e63b442cb86f31ac1356e82280651ca210f46ad8d571b720e5c6dd50459b7a14841b981c30e121c2c82285970b2a151476882010ea618f26add0951ab20df46ad509587020e146e04ed1838612d47688e3707d141166de80651ca2070c25990451c76452c6d9504585b20b8c2598675088e1be41374ed1896a17541f54dbd9da201947288dbd1ab93b467288065208a35641c38db880cb3b4403284af1ca212d42004ed186e6070c7684e5186e639446a981c321293946728910d9b3e1b0e0a88521217d154e386870b0aa61b0a72ec02d1cb943ae387870d066e56f27eac43d2b9d36fe3108da28387070c0db8d948dcb1c3438585550d71070e0e18d8c88ef1c3438586e508ed36de4248fdb1b6d0d0e386870b2819070e0e183431aa51ece6ac83951ab511de2a984650d710d0e6df83430f660e1c02a84768f670d0c7d388470f661dec6df8537034e3f54aef8ff79b6a3fdc2858da49fef366c1cc95c90ad13f567ea8399072636c27eacd9700aa44321a1cdbf068639461cc8d9a8c971c3438482630de254921a1c1a71b2a36fc325853700aa442c13b870d0e16365c016850d068636947ea856b24a61b143668da71b3a1aec94e8e511b313f562868ff686871434386870904c6549436283431faa56d2325cdbf1b2a069c38784b50e1a) (q (ReplayFast.packedGroup 6 0x124438a4d67932e284c50f8d670fbe3e848fa89d90c9702dc32543ed932e284c1f689551ad2287c6b788890fce359a6b7d1f52bd627626b4cb25099a1c564fc935d11a50fb650c8997142613f427b84ef0a02359c3ef8fa11ad24d0405a83ed1ade287a1f6c339066a195c8fa871513b216a41f64d6f964a234c1848b469ad3284c4cb8a191ace1f7c7d084fd09de0ce419a81eb2a12287c5928d6923c2178c6b6c0b707d135a626887569acf495c4694d518c0e089a372cfab24ad10c607a84310ab60cd419d8d650892354424a86f10dd21b944dc4d5181ea265c6a88a1f05de0cec19a84490ca213bc280867f05f24c542b780b513b2234c4928d61a4ae3eac8f14d5181ea0cd4218855b066e0c0409f80e1076a070c4dc4431801e005c2188d51010e03d46b2849506760cd422484ef0a0203846b0813f060219fa6a8c43101ea13f427783390a020cd419d808513720a3c6a8844901c204fc1f4830105fa19fc4ec85e716221bc43768f629aa310c407a82f901c204fa2b7c0b7027d10c607a8d651ada03d419d833508923594218856f1ace125a2b7c0f506760cd422486511aca11ec2488a190ade354498a8d6f143d15be6b2849114320cec19a84490ca211ec277850112aa19fc59284cf132e1964175832523421b4a218c0f509de140419a833b025604946b484490ca235b44dc84310dda286424b856f143e19fc98a8d6f816e02d44ec892522f2478a2b7c33908c71c247414431866e0ce419a856f1ea610c494584631d460dec7524d6d81ea0cec19a8449091e27e46b08955132e234c6b5c2eb26b935a607a8d6496830c2c5a04d678dda1bc47064d65866a0cec2224d63860204fa6b0c48f0cf627e450f899711a6357e177935c9aaf08d418d94149aab3c641c383931e85354619a833b0cf611225a3c4cd09a227e45128b4185d6530ca0b4b33845e1a348d54b258e123ed2591c2ef27692c4650f85bb12492c364d7840f13792c162af954a940b0c548d24913837a068a482c30b257915ce25f84c3098a13042b9490186364be23e3d01309a91eae19c8335241d1d3e0e3817e84c7098c78b437785ba080a147c7c7051e0dcc19b83350f560ddc482837d12021d3c7c5490586ee1eac3e3828f06e60cdc19a89011e861d3e27b84ef12090dde3e3828f06e6005c007837707121d3c043490583921bd42ca47ab866e0cd43d54901866e0cd44808f6d072a3da2480c38306fa3dca3e3c3350f8e2414147890103923d1c1ba8f568f8f0cdc19a8f6b120a0a3c7bd838b0f8d24161478373002e003c043490192023dc41bc8f8692030dfc1ba8f769197043408988ca90c319b4a48428f851e21820b2c03902c923f606a916a90c30cdc19a88611c26386c1ba8e2090c30cdc19a886107020e347b54861866e0cd47b8837b1ef51b9619b83350dc91fde262830f2b811fbe2c383b08e9f0a3c19b83351ed20e3c7be81c91e9d0a3e1478337066a1d3a3e3cf8103923d423b0c39327e51d3e3a78e0f06fa38423a7c38906ee3862147c391051d1b967aa8f4d06f23d92361c83109b9192e19c833507d116ae06f83b28a570ecc29583b08ae70cdc19d88cb24fe23aa2a9c337066a496228ac48f0a2a1362295c0850b21145626084c511951426244847f1409105e4e49291117d0d8630283fe86af194422443418e164a8a171c47f13650a3e19b8335072e0e147b442639e5a1154747425b851e448a100c4e909e6178a028c051073201f20e8c50f0ad1070e0e88dfc835b0bd42d984bb0e31019636a85230e3a41d202ec59d299a177a026c04d1b5601940e1805d1c7614b4259826304b5027e352846e80cb01940e1805d1c760b641718fd480cb35646e4804d80ba070c02684b5095e019404f83ab250e021a04fcd9500ca017429681c30966027a073c0630c8642dc430865c813f1d8412d406581ce01948868d9880cb039c6cc815100ba14b48758d8d00ba36d40e18e3b1aa6054429690eb0ab606b46ca826301ce027c297806500aa0d0403e877b109e3fda073c3530e1e017419a870d0a5a0d5c6a980e7013e01746da852f038638ec0328da1040235940138361035a41221b0c61b0e121c2c6ca8da90dea1d3a073c05d1b6a01941b080e71b3e36346ca905b22061fdc6b9880b0256105c6ce83cd07523ff2073c35301ce35721b0cd531b1a070c02e8e3b0ab606b402b8353013e01941a090532bc50d0602e852d038600a41a082011aee09846d6434180ba14b40e180271ac609846b3409f813e354c0e1805d1c6e16a417282d904120d0425a84af01b610021a0c1c300ba38dc1d080b91ff9027e04f80790b5201746da8361221a039c1dc834086c3027c03c85a900ba36d42ad834106c20ee21a0c05d0a5a070c25a84b31ffa0fac6ca8f7504b70984223409f80ba070c04f8e370b520b9416c8209073a037419e41ad80f20b9416f825b1b29027e2d4805d038638dc25a95431ff9017602e86c31b3e054402e834121d614ac28381c321d206b404f8d9b00ca188c6cb8e5d1fb621246d28d95052e369c29986c70ac90d066cb8d9b035a019404f805d0d86367c3118e5d1fb621242848d8c835b36840d68d9b038608046cb83d51ac906b66cb805d0d86367c04f802d00f201743618d9b0ae60eec6b0806503861c2c28690390fd63f6c7d38849035a) (ReplayFast.packedGroup 6 0xcee77081ab1dfd0ce618080178e9a498a007c017001e192c2f58339121256ac80a831711750ce619d83390f560d8423d84890fde267a1b0c017001e130c27b84d486730cec00b800f0c960d842f584c306161cd444a880509ba11ec24488610db9005e007864b0bd6005c19c89af118a0a3c8fd831708f622548d287a111b213344fc43398676005c304800f098617ac19b84b9081622fc8c891fb234a225423d87a1028e0514061810527720b8a00bc00f0c960cec2f58609002e231445384b9062a469423d8d5b0912237a00bc00f0986192c19d85eb066e0ce48fd8317112a1e840a380c30802133400b91a5097227e200bc47b1ab61422007c33b06c226ac19d83610c9627cc1d9863306c2005c4e48553001d005e19b833508163c8478683791e29003e25c8337066a003c1d8847b06521f944028514801f005c00789c90816021c1c343b386760d8432589f309720cd41d98f2908162724376862f1e760f4c78946ed866e0cd41d8847b0dd356c426c43b386760d841d944f7867617ac4178f9909ed1b764f2899f146612e4ad544fdaa5647ea27bc73506160c54304893489df0c24a19433b80420cea1fed09f09b90cee325833a87b30134102433b87b213dc27e8619067611ec2f583370672035420084bf099a0ff427746b9862e4692277c01d1212136449b882f0d023e6439789ab146e1d8447543fd8eaa0f6627b84fd0c320cec1ec84cd07fa13bc00e850106e611ec26e88330f221ae41c386ed0de6487235cc47b002e003c03c80e1010e0c0409f926301ea1b7409688fd11651406208840b13bd13be1ec83fd06e6133424b833a87fb13f427b83d907fa133425f8619067617ac00e850109fa13bc3ab86e906021cac2f180b501c6125400b800f139222fc4b194e1010d140623d933f09ee140435c8937097227cc46289e5283a274249bc33709b220bc7ce8f99126e28a44f98999081e3dfa49bd1a523f624da4ccca29135627cc4758a0f09be103c22a8f8e87b313dc27e861906720cdc1ec4937861622ea46ccfb50e122422295c4c307671314475433b876613dc2778337066a14ac2f5801d051e22fc26288d9105e3e6419d91fb062624da46cc28f137a007419c833525be26bc1f481391ac915ce24484d886773e647ce801d066e0ce419d84c5028a051c8fd81050186571420084d12582283a1d9c01d051e17ac19b8339066a00841d98a29139226ac1d8855b06521f8c3b786270c5616a41f3840f13e50ece46c801d0ae60a3c19b833b23f60c5c44a87a1100a051408295c507664b044d943b3866e0c5c00e85730676051408295c507662664ae689fe87670cd419b83b3003a15cc96f8a1306720cd407083e891b300742b98021051e0cdc19c833511b223ac45f88bb07620c2c2ad8735112622543b788050c4e4b7c2d483e71189284e00e84c3066e0cec4628317028a0414ae289f9a58227424f6c337066a0ed24dcc2ef23e92696177903492d73e7c81648cb8976503a459c8cb12d6043c45949978e8e4d3a3b0c4bb05de41fa392c2fd0e490e1e19b83350ec248941bc83871c211d8619b83351ed21d847be498988fe043c6f84981863a35424aac08d272925063a493c28f5712ec25c89a50f5626223f7c337066a0a3c3f78980924b462c4184909897612e44f64361866e0ce4268836091a740bc3cc942e8e4b02d47e244318ba649321f6c2ff0ba61c92150c2b10399007600e82a1243a0c0421883ed027e038446989090de239c2484c337066a0a3c1d989b891a7265c00e88d3061225044aa8b25168e28621f6c94112aa00741f682a123c2174c00784ef0302249490e830124c610fc14789b90aa624244ecc2bb290d250600e82a110591c6e2ad86d28543007459283ed0e9a1d244cb8a19144a0a8438d87dc8543007459282a107da265c3a48a2506160c0427e84f709de140419282ed268202d42e994070e551c6e1858f99233e284a150c3ed003a265c3a48a2506161d3450c8b4712a9008638590f0803b287c0078021003a005c325942d097a265c150894105de13bc19a833b064a1f7c7d093b30e3219442d48b11089202d408194fe85430a844aa8103132e0a8450f800f0042007400b864b285a12f44aa82ef11a6495c3ef8fa127661c6432885a925662c4238ac1330f221f8419243579aaa3d4c70642a187da265c38a8941143e2764177833506760a8409c83250fbe3e841ab93b285431c546b48a19132e10c415085a90e361944a48847b092227e44698971ab9a043ca1849418612234a38dc3ed0e2a287c4ec899705de10c438d888311121f143f391db143e40044cb42a18e2a0bf44cb82071f8a08244a082e105ba0c1c469899702b21c5417e83ed1ad228642c48a1f05de10c419b8017066a04fc6b6825104961944117949112e2125424882b1137227e483882a1021e06e46aa8e9e9adb287c4cb82ef0f8645224ecc339066a27626b4c997143e0fb42188339066a35a44ecc4bd13b21754aaf4d698cae0bbc3f48d679f9a222416393068e2b24944698a1f132e0bbc19c833524ae1f7c7d091df1ada27621f6c3ed0e2a287c17789968e2b265c592870907da13f427b84ef0a020bac17689552682234c2688a250e2a284e26689f88e2b0fb415e8a1327b64b044b887a11f6622549e6894087db359c1f6899710c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4bb23d9c00f23311ec600792e68f5f003c95647a5801e4ffa3ccc00f22091d4600791d68e9f003c8134729801e4d2a381c00f274d1b6600793108d7b003c8e846bb801e465a348c00f21991a16007926a8c97003c95345fd801e473a2e6c00f25dd15ae00785fc8a57003c9744511801e492a287c00f2479141600785cc8a03003c91d44af801e3fa223bc00f238510de0078fd2885b003c8304417801e40aa1ecc00f0e510d0e00785048047003c0114289899e1a8439e427da5460d4213cc2af2005077601f874e83a312ec26183d882c70bbc98493b2829f1f9c9da40778daa0a4c222403b801e46249f2402b80563652018c031209e44fa015c04d085a00ac2878d82805711dc6d4803b082e01dc144842d2b5a07446c68277009a1c0c0a781dd1092211c3d28fa7207a21d418682791b12353401581631072090c117950d0f960adc14281290dee373213cc04d0e161b7c1a186bd089a41646c2802b1ff5077629b95db0ad1053e216803b082e0a2423b95ad03a2363421b804d0e16053c42495b50d1612ba0a7c27d04f210b401d8d8d0a6e053c3d281dd107d09f601d8417051210b423b95ad086e01340e788f884f336a401d841700ee0a2421684772b5a07446c6827904fa14dc38187090e16190c34286910ad633fc68088470dd63e9c6a58ddb196621d410882ef09c3410419141dd9b5200ec20b8077051210b423b95ad03a2363421b804d0e160774257c1cf1651077629b804d0e061a2c2b58847109e3e9c3bd88750be607746e38d871a9200ac0b1883900a20bc43e841d19b52105c01d80771b4611dc2168289009a074401d8d8c83a301546c1853122163e9c42395d903a111de21b8d5286871b7c1a14437885a0a246d48417007601dc06f804d1b1a366c6c18da31ae236fc28781ab042a016c826442d882e367a144c4171b3e105c144842d1b360e546ce442d9b3614041c584771b2e369c21d86c71b490a2601d8417051236a219ed50d0fbd0a2603b804d1b1a366c6c18537035636fc1ca838b0a1e159c6ce8d97109210ec3d28da5085a10f46b940779b3e366c03b8395051101de03b8d9a851335646ce40778d82367c0268d830a1e36340d585370bd61b1437586df0ad636946d38849108e1e947d3842d0db235cc6be80eb00ee1ebc033843680ef213c3bd88471f4e21243d28d9f009a360c2878d8d0356351c38187091aa6073c0158875164e014441c816303b20bd43e8405d8f660e641cd8dc08077105c6d4833d1b3e3564007803b0e1a1c3c82a85071b3a01742718787037a0a54ac9405d9b36367425a84af1ae2017403b840080bb0e540268d83034e06f46a9802b00a21dec42784e124d21b1435d8da68077003c0268d831b361c343879055096a12bc385861b0c4650046d0821f051214942008d711b4a365c02e838b007200ec03b8d53034e1fb4028433d882e0cf4aed8d9e867b36a420b833c8967554c3ef433dab5201346c1814d1b46367c298850f0a22054c38490eb00ee069c0de81d11aa621243d2833d0056058c6cb85290a4a36946d0863b0b3633ec4dd94d0867b01346c18db703a101de03b8869095e12cc7ec90c1067914462888d9f1b360e2c6cb45119b3e366c2808399072a354c6ce8041037a1442280cd9f1b360dfc6cc433d9ab211ca16fc04d05ca0b6410183e50765017602682e5096a0b6438483e924e900ee17284af05be12cc01d805d01b60cf41108869037a449488c851108e50176384870b1fa21c2438580b900b9105e6d486f5082e06fc2cb850104a612d425791d88a0336a420b81bf0dea165c31995c6882f36a438782e505be1c2c29584170a920fec31982210c31105e2a486f50966356420b8d590dea1c2438585010392069c026870b1b3a36346cd8d831b46354c6d0853d00aa0e5c015859b0a26187c8678d7100e22174226875121ee369c3cc87b10c961b243458da5138e147485f464b937e192c67c47b1829e442c4b08c7b18ee1eb4341883e8f3307246a98055034e1c343848277055a442ca4c87b11b4a20a48774751ab223672325c57f217d14ae6d486f50e121c2cad486330ea1140637a86350ea113de8799099089110de158811a882f431c84b8442870f10dc7f5426b86d2445a0f9c2e105ae09aa059c15b03e502a600780a901650cde00780af11010cd6007852724d50b8e005908c851f32dc6898c391a062d04687402185d628e200ec4bb1349003e00e82e3164a0084266800f051e13dc43089c2801f00741718b25099a00843258301001e0cdc20180c301be037409f843f243a1cac19a874d0c6a27b424b433588f600743ab89450de6140426e879906690b8e010841708f60a3c27b838705c5105e29588a70c96030c06a890909b220bc41d8f9d0fce24dc45d88eb2b2a23921c3c00f24f90cd619b8335076a0e1c20b49638b0e18ea4a2c49510c124de94881470626251249ac31711bf4b0423f923491b312240fc48c58986471245fc3152afd22ce73295211e79229e007833708051fbe05a82028f8f162431f47ab821a1fda397c7c722fd1bb632886d28dbb0c5c960433b86763ac22d5c0d50449154e061958a8a031404586451581aa100a284c1ed1e45086e10d825a89ef003c19b8403066a16aa1ecc76b0e310ece17283d886f3575475b43619f96477a007c00f0039) (ReplayFast.packedGroup 6 0x25d61768309026a054c59383010e5616a492b8a250fba1f7c0868f9d1f3225d40a382ad06360c644ab8a2f12861c1c8fd81d9042a091c775494d918e03dc373815302a2259c15b8d53129a487459383010e5625ec18d80f524ae1d5c3f086350f22073c03c80850266122c24489b4929b231c6a9830901ee4d7492b87dd0fbe1f947ce8fa1100a253421189d51436131424484d9028e12e406189e9016e038c042802b099a101a4eac1511aaa25444908c812076477c64f80b713a935562628489134312ec26c494d93ea253450484bb0cae4eca4bdc15302a2487459383010e560c6c09f875701c218d40e7496785f2055a46ac48312e1231e07b86e7132622dc262899b0912231c4d084bb281e13644ad8831055a3e843f48946918f0c045938303243a055c15b831b0632231c498415782ae054499248c7933612240a989a70eae5074a0f898d130a48ac25c897d0582469420588a3842a3b8a168c6812a9503de37382b30562228c48c8947116e256c1178993002a007c18784c5021a046c817879b0f3a1e843c887cd10324f2c1408681098a04d417881a70296231c4c6898908fe127424d8131025e0b44a868459005203dc0ed914e918f108c248911491471b9c1598d530562007c00a811b044622bc9ae925712ce1f74211849116524ea44bd42238dce0acc6a982b112da007c00a811b02a60c149da87dd0fbe3e747cc8fa1258a22ac44f822f0446228c46a8113118e355459488e69aab08bc18287072902543413f8d8a8447054c11188e701aa130c8ea48d583b235ec6bc87ce8447054c0aa831d04462c9c30388e1035a23526a9c2eb05da24524b6c95112da4cc446782eb2a3608bc9ae810d28ee1f744fa8a2514421a84251820f212224f263dc34728b640ca48dc6cf23420ca248bc35110f300ac9514877827a0b9a3eccb2702aa055c0a8889f1156238432b83291b4a1f7c1738fa1027a327c81d46e78dce1f6443b9189299e069c27c84f1010a038406f858f02a605447708e3d28a23984044862f10f23c0a43bd189010a246a3ecc6e7231201e4a678c7b1232249c2458d53113e1a042ad8877021a043c48b891d0d6a1f6449548778d02156c43b81309aa7227c6a981310f1a3e7426f89209aa7054c082810d054e245a63dd18901c2533c27c84f106e6163c0a894510c6a3c224b9d33328f9257e4af83248fb31f6496b495fa3421b42373d4cf0b1a3c2436d8589002a007c4af811b299e3c2436d85890b1a1b9c4af8c7b005613fc278815302ae0a8c169831b0eaa51cc395495f82a60a9c6a8897312be25b42088efa92e7054c15389731aa33c1c7448d4d84fe3b826a5c2f50b6610447f248b38bd622ca6a4c5eb0c79351e244940e99ff1cd430f84da993f39040f68ec0993b054476241a99d6237cc0d48ee0990328544a88657143531ee00a801f023931de18895112781305e184830b11cd2f360898fa897930ac42c6870096eb19b47d1447188de11c4340810520cd2d1e44487e72a352ca626794f2964f1c241808fc6964b1f7424c913c96231ad48484b0d8d3e1a64287924c8b4f16fc5868743095a3f7416b85a6961b0b4c7ee4ae58db2402251cc6b10e7928ce3038744945306348014685844e1a1411045e9899a0d7c2f44115822a1a341878fa8944b4a340a248f583ce23d24f2c9e5144a319c5148bcd060e324ca8d87e5100a1f747ce82eb152613149ae81451916041451984cd08f6121c51c919a946f1f74a8d4a2999262a4c2628c67061228a460b82eb24ae1f747ce8145020a1f9440280d526ba322c51b847b090e4ee451cc35f18e928de6498a93098a28ce26c84bb09723274a0d8c809453279498a4a25a62a305a4f2cc6715260c2409e8c93016a02dc5ba8c8105da12e450c8c9d20fe26242448c8b193627949314a1f8612408a50cc4b9061216ec4fc4a13a52247ec06185eb0f65283e23f84d88027006400989aa93ff1ac4355834293f30bbc8d949f38602040491849ed86be571219ac1df1fce08847e283350405279623d89ed193a1d1c6498c9f09860c2c9dd8c172a362794a4d87dc93db27cc248842313da327c26786a113f2324c239887d020a3e7426f8a9293f3124421189730e16133c35084b708e611bc649807509764ecc3288fa308861c0408084af078a41424f9c491084625cc37586df1f4627b464f870b099e12dc239846f00ea0f2425749ed8e221cb43aa49e5890e31d44efc42321111cf6267873c93a3478490e89bd2a75272618489c7a8620512439c65710e5270e308860b068500c61c6803083f707ec0ff82e681172234844404386fe104c8259106801f022c021800e8ef302243bc91428b9b19eca1b947a89eb13cc157823509ea13a42e649bd85fe540c3358fdd0b8e0d0a4ddc54d1fba16741ec49b38b3a153c1a149af87de41dc75b48418b0e1bea1a4d263249a0b5416990170e7e17fc28740bd869202f41f444d7898a395c26b47fb89a20f1c305840488ab210422a87fa801f003c7d249ab801e56024cfc00f17912666007933a92c3003c5724945801e563a49bc00f26712426007956291f3003ca9a48eb801e4cf2064c00f0191239600795409177003ca4b48a7801e53d2440c00f29d121d6007951690c3003ca7b483f801e50fa307c00f0c1d20e600793128fdb003c77347d1801e)) (q (ReplayFast.packedGroup 6 0x201436984dd0eee358c0708975091e10ec58f838b073238124bace79024a382a3bbc0f5088210fc38a8f4707321dda284c031097224e42848b2f0ba6172c4bd89750fb925ee2778ae892eb00c425c893911fe0c242628f9d1f3240bc9608b0716564f142118b35290225ec340823d24dd142601884b9127223fc3848309098a142457485d9016a171c98a8d6315fa0baca8d8d6b0fba28945958f99020a04342118b071d0613341e484af24420dac2f5847923f61b6459a45098c3600c425c8939061213140f594330fba3e747cc814709be030c082820111fe0c24284866d0cee199420b8b310b3a1fec3d98b35233e2caa284c3010e120c2439385091ac650dc9608b2a8a1323fc0818afd1ad62cac2118e83078e0f242f184af24a248841b5848f092242ca0bec5091c7d00c649c803101824b6c2ee8fc322ae081a018c93912ea19ec4f983010bae05f44be8309098a0aec05b856f01ea110421f89f515c62bc4175951b091228943f28e490e2a3b2c7a3810b100a00c4a1749f5a8a21c74784416985d605a241fc31b22c91f5618c883e895b12b43ea41fb809a07ea14dc2db0535169e3a485a680270c74519400b8016004a4f7c2af1aad052626581488e530b7439441dd8a4207721d9c2d9076527b60268d82848f0bc412349e98e124e624f0c2c72969277e38392c293b70be4a14483fa8b220fa3d9c4cd0f652756183921a8e6f131c39b49998f6226624dfc2db2b4926d61758fbe93370c3ca894881863622024c9c51b2a0d1d4627c8750931b0bd49b94703855e1c0a4c2c30f27951e9618d87a48e530b94394497592fa24e41808309131a26143f288050fba3e7418492c112ea2ceca17841116420d1c05b8fea931b24e4180941f0e122bbc176935d25462ce24bec93906020c243368fc312fa1f744c2d51b09de2b8c081856e92fb24e4180895106121c247ce897d25824a8c59f497d92721c24951849906123e740a380c3028a3e6449c905d12fa4b0459c497da5ae1a048fd85eb020a12648fe810f15ee40bc1e080b71612100c81988691f9125ee2668a1292f3133c4ff874092eb506c49c496d847a193a4adc423091e27b24abc4cd28e925463a39262929b45bc3ee49438e924e3a49ed0910c2e23d436c4879a45621e249cc4bb148a569c24c80b7262a2c6c580830905d628949ae8105021a2cf4587842312722d2459484cf20620c6c35a82bb08f21d645199029054d24e625d8a450932569c58d8309016e4c54580951b0fba0bac9ae8b3d08463e64512810529021a0488a848f10f124c60ef93009243054ca91490981724e6a473c2fd2b312386384950091b705540a887ee919f0c6494b48c1863a0b9a3f7c2fd0fdd0d8e1b1925691371a2c9854899845e41a2432c153193a3bb40d58f348fab12c41f8846e8ebf054c0a8940481170d7c04546f184ca0ada373c55d12bd1b96265883d23891b062f893868d0f515c8fd467f897626222b9c2ad145111ce9ad88e086c71f747ce8f991155097e177925684471a844ef41cf8976055e17786e50fd1052e7eb836281ef1044785401b82a6054437380f70ca2006c15982b10dde1bc40e780850cda052c12f81571aa60c943ef8fa12ad6088c4bc425f803e005408d895b116e25f408684871d1d052e4b68992803703dc37384f102a605542818151003619fc15b8709164e0c04146830305220c6c18c825f1aa6052c50a88cf12422544510893d026a1c1ca0e941709964e840ec89f50fba108c7cc87cf099a1cd42398215087e3ab41228e6e8297006c07b84f10a0619fc38486e706020adc593830306360c6412f8d530ca20c943f288050296236c47386c1098603d42b9856f1181052e00d80f709e2140c33f87090dce0adc593830306360c6412f8d53064a1f747cc8f9d0fbe09dc0a9814b02a204d426284df028e016434389271136255c517894326ba041c38391cd0e6a54340628539042a08cc34b8ead10ca05743af4687803603dc27885030cfe1c243738301056e2c9c181831b0632097c6a983250fba3e74262814701861f9440287e10eda3e6432885730d0e15bc07a86c1864a1f843b6815302a2122438a94ed0da51a1e328815313de24e44398489238a17ac45986d313b61c74aa44573897215ca12fc14b02a222644cd8919128e264c45b89a71262122491381350e0e50744c68e83254648ac1de898512fa12e420592bd234a37c48548eb70d061a1c2f9810702be1f54412401b81ee1b9c156826504be15bc00d899b12b6264c45b89850912043418784b91be1006e37380f704be09942b782ad0ca2003400a801f00361b04aba8909119e248450d8d61285924260ab83250fba1f7c7ce8fa12ad623844bc88c7898a40ba44fc927113e355449448af891248e2455d29123fe47ea439c8c123f627ba3ecce271d56049473e46c18cf603da0abc309060a22ba07bc8c7129a227c17680f711b61b9c0068155002a006c467848910e61b04455875302ae24243ec415785a60c6c0ab82b69157233c59383010606055c19282b70fca0c6c40288e70eae4b4ca0f84b9118121ce46d8489243a238425d958d11ce259c46d8153056e22ac18d903110e61a04a91494d918e03dc373894d124e0bb41848a15098a25d4515924f0976495c2d485bb0fca278440280b709b20fbc2438347137d) (q (ReplayFast.packedGroup 6 0x14420a9c00d0a1d0546006850481cf003428040cb801a12ba02fc00d08ed00d600688428063003420b4023801a0f6200fc00d0685006e0068022802b017c85d400d8062006c0d3801f001a1bd415d82f9001a007c01886f50036069c27c927b02aa0aec0738ded2b41003600d815102a637bc07080df006a039c00f81550fde00343ac875706022c22006c0150036069c006815102a637bc0438031003e13fc27886f70dd6032c3aa85bd18f6178a065c01f00621b7c37b80150036069c006815102a637bc04380e70636092201ac031003e00d4065874b090a1d3407382af02a205543f784ff09f213c4281891526822464494892b05d6493c4fa81ab8b524dd2065c01b02a2054c6f78031034e0aec07080cb03560ca448c41ab8062006c0d382bb02a2054c6f780e1019613fc278850309f24d04493848900f21f843f28791100a04cc07a81ab05f6227a0d5c0310036069c15d80e7003e05546f68d630ea5032e0aa81511f7100d600d81a702a2054c6f78031006a0aec0709314806b006c0a881531bde037c00f80e700620abc36f86f7034e00540068087006a251c0ad808b005d00d600d815102a637bc00a8031034e038406f801f0e9612143a686df0dd61bdc0f5800d010e13fc2788035035618ea01ac01f06521f7c7d087dd1f32006c0a881531bde00540d380e103d6003404385eb0c6200d49ac808b10e622748ef80ca8493022c49041ab98f6179a073c01f0062006c0d382b90dd6259c15a40358036054c0a88f311d7a06ac774403182a6006c0a8833b003e00c43798035034e003400a87d51dfa3ac47708f07010e0eb41d383731dee3be47158063215a42da01ac1530036054419d801f0db600c600d81a70faa054c0a8833b09f213c42ca83ad06e6007c2c886330c6a3ac47808efb1e06288477b401f8036069c27c84f102a605540a88031003e3c2401a82bb057209746d4886528060a3412a8595075e0e9c1488474806b3c2400f801b034e13e4278815302a200d443294030dde1be42c983ad230d00d600d88650062006c0d38153002a05442c390f32805007e7848035003e006c0d382b8806b3c2401a801f8062006c0d38153002a007c0a8827701ce1b1408e8eed10ca3c24a018e990dde1b8c87983a71e7e3d041b98f1d0a82190c22a40e7802a007c08e801b034e13e4278815302a23bb443294031d3216542c883a7218a017c3af861b1e3a3c4c79490a51c85032eaba8472806b00c400d81a7056a099412186c50036069c0a9801502a23b147768865280655c479f85170df243cc1d38f411e5e0dcc0738f1c8063006c0d38153001a00540a88e751d8a21947849403006a00c436286ef0dc63cfc7a082490a2e190c32e88630fe2021c1b983ad21463c4a018c01b02a60544a018f0910ca3bb476281a709f213c400a801f0b2a43141b983af074e3c4c7978f1d1c56018c2a187eb207a032c1ad90b71d32113486c8f40803700c446d801a913b28244e685bb1239121660b89a7062e22da018c8f3113a23c448884cb11ce23b41848153064e1f747ce8f99252222ac96b8735018623bc34085eb116617c4485874d120e243476b803120fe467c23d84851206422447b48f191ce23b444e830902a60c9c3ee8f9d121e1d1c47f89071dda23c426f827f25f63d043508902921f22744838031098a24344768309166923b60aa815105da1fbc47648ff86362cba473c89d121e23cc48383091272239c4768b3b0b7623fc2d484c505de0c9c3ee8f9d028e030c0068015016e038c9ac808696770c244fc48e793f216a44734b35891240d2598d02f1f3e3e523fbc4b90fed2cbe81886a312412c9e05b9120964b0c148d84b21891e022a58fd0330b252c6e25e89f8961f0bd48ef85bb20f52c367ca810d26bd062602d818896131c2c18d8fc6960718149c84aef9f323e742658aef02892bde082942495df46ec96b47d582a605440d442e591762bc214dc7d50c122c1c2668af701aa108c2488225053643a4577919a8537089424886a906324284113915905360b5c1728b02960f108c24884cd06d2027a581c1e729521d3c45d857b0e012c06177947695fb2c6451d87f716052bde30481530b5503660c780d904491f562c486090faa2bdc36f863e95ef162489785890faa1244304869b299e035421192510f652bc62578fa28fab13343ea83c723b11f5626684912142108c237836b15e2182400f800d0faa046a578c423099a1244237836906d642842c488bb0e020ac47f68fa295df43a47f94ae98c7e16743204a3383a600fc0e64a2f9de61c7477a476380b202243b14a2b8476480a514c1dd22ce14840a891530a920e9c2c9859527ea2662510c3d321ea187c72d4a1b80820eac76746ffa54621a233ac6750dfd2856336874d249a172c2df87270df60b542b8906306851e9e21284068b7b0c0439545138a3a146c391428b807e3b3a079c295051603ca0b0c3d70a2605843d385bc94270c24a198b25236127d6261945c92fb38ec1f743358632077c11081970e120bfc19a94b108ed0cd617f87090632077c803833492f7133c3508747063a1d024bac34b07751dde177928c8a131f7419343498e8e2c34336834880630c2426284b9127200c418085090e56407ca3d865116620aec57e848905d6546c6b58a250fc21f94595810b0eda) (ReplayFast.packedGroup 6 0x567449147979026248c3ff879687b74a8c166c3c10e1a00ac98d8151091e0d1c91942c588ae0f6c16282cd143a27dc511939711a2285c4ca891514220c242e6895305d60c943f087910fb60c2419287e10eda108c45686510d9e1b4c340855d136e123c84448ad9ac650dc2de47db899e03d40978423020a043425b896f0da31ad445686528b9b040c2e68d62859b115c1ed82c50da20b345168a3111ba133c3848423096e267418087db12ee1ad43298903020a22b2481c3091be212e495189e28fb71314086940f139212e407a856f13c50b3636882cd09720f6c22b82c50fb61c2424c84231206261c4f884cf096e24544ee891b118524563a491e1122a487248dc4cf166223b44b284110d6a194c4d6848f0959240e36882cd07b6115c162941b0fb712e451a834113d50b3622b83db058a0b344d182c3098a238a166c6d10fb626a43848333066222e409a84c521520b346f88105099e503c4ae86b50ca622c621184b7115b0fc423c48a5891e111a3edc6d1115a0b0c26287db11ae229419448ad8586131447448a58e121f9440284dd081e240a3edc749210e4874340865112351b4622b83db058a2834505898f060223242628309058612e44e78943016e27f498a894f05d60c943f2880509ba104471489b0858b1b444fb82c511911b463ed88a50fb60b143ed84bb11ba22e4177892711ae4f144588305276a058c92787e10cae16a43b686d11159249e45c870b127a240e95188c28da3240c302808d0d0218dc2ad86d09207421c04688ac91ef1d043a286050eb11f6e511870b0fb6285c468899506120bbc38583250fbe3e843f4895325464c544eb80b523be248a3edd2a30f450f6e22b83db12061f6c495898e8fb71f6c4958a0a8fb70cb4197893313ee249c4eb921114221f6c2d8840d136e124c47b835f096210a49f08f6b1f0614943d74927924e23444a2810516512516267870b142621cc491493d881e1f6a499c2c5119224ae35088a6925314441e287f0924f48445084921a6e2477a481c45714460f6c51a88a5858a23a2450c333066204d426290a887b70f6c99f874713e2506c50648179e16546a361c0f50add0f6e19c8301065a0cc499f87471446289c25c840f203e16a41ed88010d85203e26182c2858b131416247d1906613723d1c4bb097a275a162c13506620ccc38284bb101e20c44d042c386660cc426c8817105e0b141618812829712ec0a587e888af248422b8113021e130422688b911621e8c05b80b51186228425c82ed102d1e8e260832d262a22b41758817097212ec46188e30602358c3e8951b0fca201426e88a5283e235c20887a2914b10fc2208e590e3a3de23e8c5d7061622943e888e8902f0ccc198903505960b3485447a39c5222f23cbc5bb07bd115e490832f0666130422c88191066136425d84b908ae20743cb88e3025e03d446183010add115e19783330982116440e87a3026a205c0a292fb059a115c25c84bb028a0c4c48189a312ba24cc4c383010bae1f42490c8d1102e265248fc185050d24761e1801e88af0ccc197845692331aa4453490d8e0e2432452c30706122292450c91f102e228248ac5230b7e1e94843490b826a0ccc19884bd121523ce32885bc8fb70cb419887da902f1324479901b2b991f6e17784bd0b621f6c8fa445788ae205c22c49118bba4bfa487c13506660cc425487a3028923e686d93e2884b0cbc241842511f1243609a83330662242e40987dd04bd241e1848a24920751f40a28309135123fe35a908891f304d419983310992120c407881711e523de350908891eb1e9422385292485206e382813506660cc4409880f10fa223c9d986c925ad11f63828333066212a43f39594884b109440d847c91e70ccc197810f08b123c6097916d0d9d23be26893ae91db1224ad948eba8f619ec99a48e7846a470413982ad22c11386185870703b20bb427048e5831a0d8a46dc0cb08910db61e083010bae27cc38484b70f4e13fc47a8427003e105ca3793e706da006a45dc1df04aa4e0ca4a48b78ba61d248f0400d960e0d7c00648a7960e1334248842308de4224006c36b00563a0c1e383c90019115e1988333101d109624d84990d12115a1f3c66d28b6110c1f384250b8a007a44fc5870775215e315885723f52276038885c910301ac0e483a721e521d6951915e90e70f0405c838725b5219602494ac90c7381c7a8812b1ced08ae16d822a90c31f9440287dd1f320c2c26184bb19fe493a421c5b116350a2e2ce9484837306e414548398a460b962cf801e801b003417247f1801a2bc23f6c00d14290d260068348866b003419a47d5801a25e23e8c00d1279003e006800e8f67003457247b1801a26ca3d7c00d13851e9600689fe8f3300344dd475f801a26f2381c00d13a113d600684f4866f003419b40a9801a02a236cc00d217d1af6006899e8d2300344cc460f801a25822fec00d128915ae00688f88a57003447540c9801a032228bc00d11c9144600688ba8a1f00344534505801a2202281c00d10e91406006886089ff003430744f9801a20e2278c00d0fd912be00687d0890b00343d94477801a1ec2239c00d0f5d115600687a4882f00343cc43d9801a1c0a1a1c00d0db10cee00689e88523003435e428d801a1a4212ec00d0bf90956006856a849300342954155801a)))) (q (q (ReplayFast.packedGroup 6 0x518a3d8c8612b2912b62568e828e870c6c35a832c8e471e643d8846e8b47133c21187090e463f7433b82d30faa168c3a1481b88f6208a3d1c0310e4508f611e92768f2f1fb42e585bf0d431a9434d801e8c9b02542d491208b4f0c2ca1a91c488571d243269394884b0c6c3568744879710a49a343678e161d0c169833b096e167c7ee43418bf2169a197c2ff05b200c43d285d90e550b661e38844858b1ad400942c38d921c5a008c2c505b2285c161801108490cb626888f680230b141a08a2308460b6450b82c308f6122c4db88ff058a0b6450b896f0586122c4db89950022203c9b186a10ca210ac50e85cd058a0b6450b82c3091626dc23d82b706be0cbc070886280230b14468899505b2285c4b7810d0586122c4db83411446133c3858423096e11ec196810312a60adc00880cb06ce11bc34089b48023133c00883cb1fda428474d834b0f491a86162880f1ac6194450e842b8f46058a212c48313ed0d0616288d106820b1416c8a17058611ec24189f7084626542128a1d105a254c48d94d6884b0b1416c8a17132a0b0c24189f70846122c4db831709960d0423d832d10360bbc3d18a2528c60d1c09481031e9a385c04282ba86830b14212834113ed109616288d10e0e0b642128a1686830b141a08a1d0b9a254c468831709960b6450b82c308f6122c4db899529ae1f747cc87da86830b6439687110ea502f61e084cd0bd202f425b80cf01a610ac00d433381ea358a16cc2c511a20b144ca8341058a0b64491833185fa4b1a16cc309058a22f450e813506821e5c3509315027e254c16c8a37026a1c14162833306623e7440995cd0f464a8c4fb47978612126426484cb236223744fb46a1812a1c14162832d06660cc405b80b513ae1e8c3cb4341858a26541628341061223421a0c2c511a20b1446489d70206254c161847b11ae2844a8d8d6b0fba27dc7cc8423068224fc35093a914451a86211870b0d422ca4267911b08de01d425b860d0c2624a21a0c2c523fa0d0451148d7858a23244eb810312a6546c6b587df13ee556c49188d7053624fa46bc135058a22f450e87052a1a08bc48148c9858a22f450e8705097a23242d88a1111a2235c48584cb1445235e90889f70992235a46eca112422288a464c2c5117a287425e88c891af043c48748c9858a040c4a988bd143a230e5a394c6917b0b14161847b132a0b944fb88bd0206254c6b588d0917b0b1418082c308f626544a88a2306160b944fb8d63117a50cc05a8922917b1f747ce95cd11a122e621185e90782518c0079032914b1d2c1444823a45e4b923edc35f0e6a1ccc2f5868111f1115e39c879887cf147428d85bc85970dacae242c5858a0b0c3ed82cb07ce28d423d848708fe27141118a0a87cf11ec180895108fe0b9450642cb8fb60b1416188a508fe121c23d82cb08ae0b96180901f0e12108c4538b071d06494434d82e485970c0480f866d06720b2c04a83e707ca461c4d843e7826a0c0480f85a90672130c3838333066248ac4fe83e7129e444c4e784b9081e208a1f3d22b131e0c5c09a84c30e0e0ccc19882eb2a3651dc512945d0fba25a408285eb0be23e747cc881312764a44a4084b901861a044e78fc9068e175c0cc83e68597130c3838d63262a040445c8c7b2456273c4a789fd131e12e416592de917326c42118879088649441a848a591c6229423f8a0a914b11ec450c423114e003491495c48fb70b0c16288a10fb6229424389c124562372452c48905852286244847f14051f6e23d848908fe28b45188a030b9a25644ce82eb11ba133c2628309144a041408690a10d6a25da22bc47f11910b2e199833105950b1616282c308f6115c243848908fe23a446e88bd04462322165c82f1076204c3f382cb2a3511f617784bb1ace55aa22bc4bb0e0a0ccc1988135098a204c3ee825f08f626a4243848908fe26744bf8223131d0b16161847f058a23244c784c309762432162c2c3090e1224261872d09761c4422b890d058a186c49e847d0eaa230c6a792a288af22e4915897e858b130c25d830b05de243446e88bd11ae161ca2e81ab249d0b0e16287db08ae0b0a407c4231149115e38384bb1142563445c42c3858a1f6c22b82c314160c044648317101e273c2b780b7131e040c4a7951b0fca201426e83c1297240cc4fe84111361203e38384b911410b0e16287db0986203c4d1892713d612e4161492790f2238a407c2c50fb624cc493941b061603d4384880f084617344a4951b0fba1f847cc8791290204bc3408105099a3a0c23c83c9128f0dac06549459d0648841e480ca901f12e44074927858a1f6c383941b124e261a499c301058a1f6c3838933124e15bc4c349338e124a8c16287db1ac6130c2e688ad0cca19dc49984b912920baca2e85eb01ba1212499c2c5101e1f6a493c4b9114222e248dd3a90fb91f6e16284570fb627da481c91912dd1f6e38388d1099626543ed8a1d04be0bbc48587dd28ba275c7ce85eb26ee4a423edc99511a20c5c265872d0e120c042e6895305d61f6c512925728ba04143ee85eb1f3a3e6494891cd1d06030c34083c704d6229c3ab856a8fb7265419c8a1711a21f6c3f0876d0f221f747ce92910186240c32886d30ab6132c7cc83170e6a17ac31d871d0c7d240e45687ff81ea04cc03c95608fb7495ca6b82ed12a6) (ReplayFast.packedGroup 6 0x11ec25640ff81fe2a94144c747051103fe2da84b9091250bc58683fd106a20cc04a80990bde1dbc3c88d63282618b407a8a9b0abe04cc1af90491e2903e646480f9093212e454e8c6111a632ea07cc9470626131426d882f1f3a051408287730186232438580f9205e31a424484f1056e3d7c50e89a71ead03e64a38313098a136c4178f9d028a04143b980c305fe133c05a813f13a21d1488b82dd06d6474c06540939ac6102407f80f906d6024c2fe494791922a245528489285e20cc3c8876d128e13c415b80b51aae358c07a812f026601e40718f5d0f0e09fc777494790661db43c888c9154a122426780b51ac603d409781051aae1d1416e91d3128e42c26abc6810d621aac367895311e51fc632887f09aa70bb45ba4d4f8eae2c1a67fccbf117e32e264fcc67117e31b264ec5b5282525e618689788fa31e443e84c8185da4ed260bc2ef16eb12247884b49964627925a3c7d7104d2cfe2ae954a9677334c45f8cda965f16d4314479789221e5c9264b1b85da21fa490c2ef1241140e1af8502842308441404b0d906220d4400876f07ba18a4a0983bd0bd64f8c54d472f95122a9424484c30e5d2c264768b94960f478490e85230c32178a578c4bb09722ba64768d1895cb1bdc37981cc90ab1dccaa89558830314ac6b14045830201240228d6285bf3f847f88601080506960919034833f3f840d295c4813f067c58384cd0922108c30c85110886111c16f88550a3e027a504c5eb271507ce01f803d03e64f4a502c5f1140906967f081a48c331c3ca2a43e787ce163a130c35f099a4e2c4468a0881834b6c06082608b3318fc31e84030a360d7c1b4859489f315fc00f42738b3a15143178618817f148c13940ad83be02fc0ef8599031e13e4a6f80ac946f122468c4a358a36528a518c4cf0ca528b61af8a211439289e24783b894470e8c1d295a2944313342018401111a11e436886b7141128762668403111a419423c4a17822e28aa281c4cd0806100486d83c70a05153e4f2940f1501140e2a6905e80ef01dc223409f884618fc281854f013d2856a5782088a07190457485030a221bea508c4e91d99283683795ae941745d4103419f899a124c2c3835f0c7e1904a8c860104b906767f09201235206740cf93bc8517149c104828b0bbd2826923861884c3080c13085278412149c10144b5896a4f8c0154a03897612e45f842418d4209049bd438f87360e3c70844d7890e135a046d211011927fe2448cda93fb103c45f49f7899e482a4f8c63f0c7a15c412e49038566240a4d1c7a50e7905ce211846f00ea4282046c4cd05ee181404689551472194c4d1873d05b61aac34881730cfa55724eec4891a350d9624893f5084651ec4ee895306ca027a4f5c30b060a2a624f4c47b0fb5278e267874723dd0b1626782c493bb124421182ff0cda2dd480f8fc322e1275e17f84cd0ca6182c30880310e56424c4a949d185fe108c26686ab0d62254c16c80310e55269e1f88460815b269c056801a91831c2c0ef88c0939f00c445649cd82ce50824e2c209040e01242164773898a1dca4e1c88d08f127061e08386937b0464368c4cf0da126ee03c8132936f04344e444f185fa13c430885bd12a6115c1e54409899e445c20486ab0d620f1c4a9860e936729dc55387e9154926c608c81170035268e302908714721aac12e86910afe18e23afc6a513461d7a149d2430526203a2edc235055517262ed85c9003d269e4d3801a878b0f140654259809a09624d6cc2b19b6481466e45778aee160400f49a38d361b544d149a98846140c87f49a7885a4542172c49105c9268e4a985bc933f10a4327499d88460034ae249998ba63f12450c4911141265634088a6931f546c5414987a43a16f42e9875692ff2a8c2188aa692f308bc4bbc185050125be035847492d3181c88d49678406081c28d917292cb1a04a6c822492c3180431f495d86864aa24a4c0fb0126032a493c5eb2a0922ee2d4871d124d19ae0c682aa8cbf167c20243ed8e9a0bfc2e983ed0cd6197c45d4137826e08c4270415d82ba057c4a449598476006a34fc7470cd61d7ca8184f90d3e2bea464c74711912116213884492a717642e3801e929f34ac8c68c8a89db13b489b490b8616242a4a4c767104d24fe25d84db1fae477a49ecb9f0d162dc2471c8e3159924ee23d80f527f924ce1848b0c925316d44ea4927a5d609ca492c30b060a3242491c70d200d1e9e38687a692370c2c1848acc91f3190c412c697105220923b1c30911f10046008876289cf004427340078022001a3b4c0110ed11d6e008875a904f00444134825802220923aec0110eb91d9e0088766921f0c241838a68885f10bc20346738cc619cc23b489f868e125444f490d9f421c14a63903f093e091a485c30717f9240e2c4900491ff0bccadb48f9860a2a3a47bd2c5191d22f63a588bc91d312ec4928d5491c72b243458a8e91bb157c31647718abe1dc48fb48d7aa4e40ba239c7470cd61d0434c847291a30c2ca9f471b8ca21c6a0d5c4bb03a206ac8d2476b8ed61fa2430c861205921762c3885c91934ac43af48bda10e181434c92b104ba1a442bd863684f70c5c38381351f3a3e6413d87ce812710b40494863846a0ab483943b383be0c647d98f9b26460ecc0cc825c8363056c0d886c723ee51ac8f6484581f6)) (q (ReplayFast.packedGroup 6 0x1c6438b85ad104513c65ef8bdd240a2bd45d9426b8e1203e4531809317c20c5c9138bd50972136c4178f9d028a041495d8681202a17ac3b980c3222e09ac1b58e830c3200c41e48241819622b207cc09301f2090425d84b905ca487c199c8a11a39090619984f1139e0ccc07c80930ca60c1c5708ac30c56297405a82fd27762a1c21184912a36230c09f87e50b5203d407d88050412081c23e89c509b60b7432884bf088605cc29686a90481273e17280f8866703e4049833309722a744508cbe904716dc32a8824902f1244411433386660c5495d8681114e03e2199c093244e136c4178f9d01f22aa4817891918d903e604980f9060e0ccc25d84b9139e2ba425c830713c623b491585cd19c630f4243881693c712e455f84890b9a008453d49cf897212ec68e8d1b16ea17341758c40866703e427883328e37174c4c3871b0c7513c626184f08667024c07c83330ca71314278433391da2b7a07cc093244e03e425c9567153a32fc65d8313091213744178f9d1f324a4439a80c313c503e6049865306660c4c3b980c3139e03e24f1c5eb128d275e7718efb037a06fc12d80e303fa18ea4e7c3010c32251c4ddc6010ad600c431885bc928f18643848403128a0da44e748a5816a1d066b180e30e5f03d44dd40f986660c4c049922709b620bc7ce8145020a1d5c07c92bb0d022c1c17f8987016a04fc231843f245d03e6049922709b620bc7ce8333205e327c67f8b3b062605140828773018620cc3b688350ede335c3768cb301f232745c440f99676335c659855d091203e2376c35f14410cce0498aa9062a0ccc329c7531e510cce0498aa9244e1c2480a85eb154a122439784db10661e44910832f08c625141e48d63145602bc00d432f820a045c097833706650a2650b833681f31bb44c3409381f20a24262830901260cbc50184db105e20ec7ce87e7028a0414962951b0ca6097c5e789ef1781194e12f8743179d0cbe49580f901262bc407c8289098a136c4178f9d01264b1432993c5098a136c4178f9d258a194caa88605065d194e26d883b0fce1d64818902d11da3282197c0c308063f844518f248127194c3a08093065e2fba049c6530e8203e41448309098a12245ba84dd05da0bac4178b4f176e3e740a28147020a030c0494741865e194c14480f90e061d0418484c511da2c246418b1b0fba3e742118463028a0414368474181f20a24329870311da0cec6414703898a2cc2329c0f90512131425c84f1ab62136a049c0b509e2024a144c0f90512299c3298ac1060e0bbc5ba8abf205a1f9440284dd08f6121c1118aaa8ca723b41978abe851303e4144865314e20bbc3818a6d242229c4177870314da29bc5ba8305278a2982381d1f5110e201426e942f08f6121c537822314c9194e19788ed14dd0cbe3a3822984520b4c4a8428981f20a241979211065e0c1c329870305da18ac5ba8adc8e07296c60b8a588ca70c1c32981a70e860ae477d46538ca60bbc5ba8a430e06137423d848715660d7c2c5808507711c0e17790228ca7133c56e8a4516ea0bac5428167016a081c3f785cf0b860b743d287450c621d02315c3072aa90cbe315832f15b2194c810902c865f0c1c19795b109ba11ec24382231569194e26e847b090e088c558462b860e18ac476832f15b918ae56c8c1715ad0cbe2d8924e851303e41978915099e0a244f186530bd622944768a5916364d0c59742898e1618ac3a382892562182c381462b914a23b43158a590fc616d43b789d5165e02542f589451ac522964768ad6865f03e419d88c9099e23b431587e5100a137423d84871566108c84486b1065d18ae4768f95152903e626780f92ace18ac5ea8a63098a136c4178f9d205e2f1481886530c0a13145ef8bdb0eb256dc47f82bd1766051408289ee8c5703e431588558d6a229c3a1462b81f2559c31584c510aa136c061882f1f3a22c447988a50c0a488479282df114523ce262956709b620bc7ce88b110623e8481788d398d6477c5b648b1a05e3182452d567098a136c4178f9d205e31ac63388ff15ea303a315c0f9154e1c14544830d153a18ac52681d905ea477c49f887d110e12943e78805045e50bc53b93bb154918ae07c9567125603fe552942f01fe20c2204c0b501c50ff645280ff9f422bd44d940f9899e03e45ea8a630972131426d882f1f3a40bc5e289e32062194c5ee87490bd612245ed80ff169a16d41fe40ff898a12e426d882f1f3a40bc19d8bc481f3133c38580f913c6194c35a93c501fe0c4c2048cb919a612e42448df1020a22c2204c40901f203fc2628313099e194c2f593c52062278c4698cbb285e20bc41a8f9d0ede05140a3862b020a030c2ae8a2d194d234e26283130bd612e496f8773105e20d441980c31f3a1dbc3b68145165e04145c28489145a2dec2ae86250b521fde47986d2881303e419dc6b513ad03fe26786530bd64f1435a89e3153a2a8c552942f106a1dbc59789d7149903e626780f90c0a1d241a09395210e28e4169833a81f303e407f840919721fdc6334409898a10242f588d325be50bc1728cba91a720bc41a8f9d0ede40bc5b68b2f18c11026144840918d232ec3fbc10d0fed10262628313285e20bc41a8f9d0ede051c81780c316da31849c585b52826317a07fc70b153a2a8c52685b5060203fc2f5845707fa) (q (ReplayFast.packedGroup 6 0x1a941b48eae81f3103c20584a515620b9467d840b081e1314177931d123231d2049c08d0042023c249822301f226ec249840f0126030c1358365098a051c7ce87a10fba2254a8d87db277631621b2c49315b62b6426187db05de3e5a135c4930126030c4dd84cd04d613140a38f9d0f421f7444a951b0fb631646038b1b06ca2eb2135c9bb092613345368adb09861f6c44b87e72a362c6c540836514ad024e9c582610a9a022a046c4b90042102c047809308c602345598be70f3233f4177862b171e4b6483f93b3298e11ec32885a911e9023625c848906ce02341358ab52b1a2ada046c48909724f145e3808d098a503c2968c78811b4f1425c8a65156a2a2c3158163149e195c0468a7886cf122425c8915137609ac24484b9156e130c1b392d3166a17ac41982ed0eda1c6c5274463812600840478463138a01b44c7922b1a8a0bbc497498f939e01b425c8adf14de2b74261862b14b24d5c23d87db112e1f9c57a898e939f0c1c1848a6e938b12e4244806d0ea609ac4dd84890972270c5708a73249e18ac24783d714ba02d472649c38912251a036c35f099a4f1403649bb860e0c2c1848a7288c71e64049c4b90042103c205808f012633e45588377891209ae26286e88127023c010840f094a024c1358d3f15ae0bbc262931d19361d0c231426b881e129425c848904d61d0c2a784c506ee14b46a1454f95b2563456d426b891212e44f2940f14da2b64315816314ae195c05a93150a9d024e010840f011e024c2528ad704d6118e9158d4084d70d7c25c81e919361ad4818826b08f6436c23141e9898a4c7417585cd18a9024e0478021081e129425c848903d2024c56d8947ab624b4a252c307061229b20f4c08f09121c241af84b90042103c266809314da0c044a3831b146217ac305833b14ae0bb40ec8b1b166a1f743ef84a3094a1efc3b28219045a030c1738401012207a24a3ca93128e295c17681d916362cd43ef84a3094a1d9411785cd1501260e06e8180928f02d46b18947019e034c065494786024e2c22b8b20925f0c242628a25020a256a049c4c504d640d41748092925b011c07148f98c7e18ec2d4871d048e418c775819502a514b625d852c91eb108c05a88919122081a46ccc3f15ea2e5a447cabf14ce487c56083070a59205e2448309003914b61778b3485830c1c1858bf2811f008404795670a5a223c5ea8a9d194e0c4c2088487197223649088cbf03f246941608df10d0217ac0618105102d23666538487098a04d465e87050626260c2669567089a32ec16084d91be2503c06180c7018a20c4082810718c23e843a19205197e307c1b381f90bd61a0c9108405077a0f2485480fd0842006c0128768911f0084296808f0816103c6568a9b11b248444508cb290371314447879b10624b5c8fd947d2522136434085eb020a030c40d48d9881632c46578d5510623e848ef920516f62bd460e452d91b2229401088d9044603bc207852c91b3023cab388f50846256c247810521121a0446c922b17c227fcabd48d994c62a9446c8aa891eb0d7c266808f00421d0c47a806d8c0a4e2c9f18f93096201b247ad56711e2103c65d8a9d1a8e3182478ccd31546351c4f240ef81de2a8a111c4930445229624980f880db0d7c266895b091e01b47f688f508dd208e553940f18d50846189813527820434117879b0f3a4e1c3b287cd0421023e0478799860218644dd87218e12251c4a280dd1ac5168e26689c28a5b32fc9158a9c81270b046f880c3020a024a281c48924562a921bbc2c1234a030c504436789124692114c2fb01ce1c9a047c08f004208a454e8cbf197210449158ca68453023c010840b081e12e46568aa305ca2f6c1898cd719a612249428df10582319c08280c30dd903be9158cd6811f008448a808f17aa103c5ed408f8042023c1149031099e03bc5518cd31972319c2628489081640bc0868cad0f3a0d7c3c8812f01ea108c2d1848f088e11bc39086b108ae0d9a077c411081e32ec6538489105a123c15b8f60811f1d1c0478aa319a632e41898489081612e41358cac811f133c3848411081e329c1af842312b6123c18085cd08de03bc281861913a21cec047426b9be20b0408280c3145909a6247850281f3108c266835f0b0e4224a8c83b106961a8423b8f92812713341af938b111a1e6423c4021889a024c07c826b0042280c13484c50612136c417883110763e747d087e7205e546c1bb95ab299614e429686c527762f044968bb7298e4ecc329c5ad0b6e23e2296c09301f209ac0108a0304d20ddc18484c509b620ec3f3951b0a5a56545e0452d898a136c41d87e706122bd4aca8c091aa62d52278c5b1298d0dde50184c509b620ec3f3825f181909a65018a73270229c2010c2e504d603e4134837709722fbc2e6848900422eda1bbc26b06ee0c2426280f909b65544419883b01861e443f3951b0b9a2efc2448b7505da22945a54269860209ac1bb830901f2024c6058bf309122dd425c84dd281e0bb4175883317a22d5c5e187910eda09a21bbc26b01f2024c5338a7309720c2c26184db10761f9ca8d85cd14bd09a611a80b5130e358c32880f504ca09a41bb88f084d703e4049844d17c2489c5ea892f14c60c5c25c90152576136c29c882f10623e747d0902f04d62f7c49f8b4d09e21b149dd8bb305e6) (ReplayFast.packedGroup 6 0x1ae6262812309be1ae4a2e492f8912077c05a87250b52137c7dd899889bf0c24262924f125e3284175931c83370ecc18484c5097220bc41d8f9d1f321f9c81784df23f622aca8d81050bd62824506931501fa0cdc0c7819b057226fca274a0d861213140918b3518312826184883b0fce546c4188fa1016a1c942d494c7262a24ba1d9c7530612131425c83b311d620bc4188f9d1f42051c06189ad14122cd429682ed176128266a291df175d26b618c82fd03be02d439289230a4e1a121d9c309098a12e414487dd105e21f4a8d84d909120ecc4d68863133126b662d91df16cd0ece17e81df0e4a53841d992dd0fdd140e26280210a06133c4fb860700260b143a486ab0d6226b441788311f3a3e8481788d313ff097439249ad898a12e426c8487091226a465748ad905e20c45068f9d1f424c5481780b511a5140e01084c50972140c47589ff106220cca078fa10f2231b412c87ff86021ffc06680d101ba032c09f47ff8ffe22b24a2c319044a48fc0cb80ca915b358c4568a170cca19dc504833684b30c6466e89ad23be2e240ef92c904b21fba281c021098a140c41788311f3a3e8481782890f322512231c0b508c525164a288d28a07131425c84d9090e12242818cae85130c647ce8f9929b622ac16b81e5032e032c144813e928b00840ef87ef009a02d417e813f0c122512506c82f10623e747d0902f18d631a43f48c0e9413065c12a822493d70abc76a40efa32a03ba4f4caa325be465491340ef81de32b24f3ccad01aa022a4f1c6171351184e25c861281d3131425c80e925be13642448d408c274b7c3c584d8811f0c640ef903114621d6430982ff066a034446089230476023a4e7c74913ed20de553883714992716384831903be0bfc23183350162029c068801b1ff2285a4dec0d5296d26a606a938a933b035430486be933303543048598931f103c02c492f98b6351c60d40e9898a12e426c84db245603a247ac8d9156d23ae25c84d92b72236606a8609271522e614d802085a3157c16848a381aa182491185989137316c46b8ca089af102c26b481ba45633923edc4c309720bd48ef85bb10fa3e840e88f99103611ec3ed86829123122456e488f95b2477c52b478b89122b5a3b3c35f00951cae2448ade8e37121c53246d1890e2ada35cc5eb25551a0e24484871565112679284219146398a199c55126c10b06acb8a4682eb023402540e98816103c2448cf8811b1c2474183c90c320da41b580310481016625c88bf098613644178f9d0e0e113409a86b9294e0234a3e929106d2016406182c1077a05d407490a8858317ac9724175897213644188801077a0f1c85480310c8a1cac21085a90f1644b41ee408f80be254c104820703c610b40ba801e80973e647ce84cd245a51f402592d6811b130c26d882f1f3a133491694a728fa012e2588af6804b039c9a340218096023c046802108920094160921f09760cca160c2c1128e121c4508aaa85830b0468e8ce715860bbc243907c804b1124015808f011a0084160804b0e361de4261888f128e12ec5018e831a32279c1e49285190a203c3ee87df1f3a3e643dd87c30da2137ca408735018a031c08385390d0617ac2f989452442285c19b801b262a009405d8c3f0eb61d9c3b48b970efa209c273809d02be47b2407d51b163623623bccd1d1a362b0c36ac4c50a591126047808d00420b0402586d50892124c3bc84c30fb6225c3f3951b08464b444508a7a8ef3347456182ef098a4c7448c8c868dab487c25d922b1a391126046808f0096008416084490daa347412f8ac28dab012c047808d098648ac44744498fca20143ef8fa10fba3e6422484c313d24b4a224cd1d1a364ecc3f486510daa3102130c2ed05de2e5a010c92b011e0234049804b0e8600843bc806d0e361124130471b890e5622224c4c5281e40d41778c8484c318143858ac1157e2a340b186510cae108c4a2844914f63ff417c957912a900860258743011e023404980210ef21c6c13084890f2e1314a07852d19091e5e55e841115551de624c921f09762cc4642471b80961d0c047808d0126008438d84d30912223c6418d190e471ddc962471b8e360bbc642940f15811c6e19290350fbe13147d08ac1157e1c5c3f4865114f61b56081880e8da3051c44740c185fa0302352c6331419168e248899c8ae7123c45c454d85f623aa133c0270ef102361e6808c84b3099c12c44f5896226f2252c4b10da111ce268847288e30c244f5446385fe26621f6d2b507d908f634e823c87eb06f450d43f1863215ca1f3c31909e90d9e0e38a2886cb0c442384357861a226a025c2e50f32012a07cc2ff0ba61caa025c021011a03e404782610912133418084230e421864025875720de429c90e91e10bc61c8c21f826b816a358a025c7091d060fc41fa83c90c32173421183010c22115c1f380310b4616f44568105009603d4065812f137a019c3c682b706ae3e7455592c518dd098667184111a2903e63cc87090602108c24787211d0642242a683f508ae098204fc0cf1305024e183830914cd0236010840b011e023404980f904d60d9404f88a114c9027e45084910846102c2668ab50c56293c453809f016a26a436a889086cb48444dd840b089a2adc68084c505de4c7463888a684d7023c046802101261e5c07c42238c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b416282610e56130c18586030d3613fca0b921f05121f7234dc08f061601640108abf05121f74a194603972a14b45cb45538616130c3018b75143e2afa047c059153a016404784c512323184458879d0f9a4eec60f89951309023e02c808f16fa32ec0108a9d0aa632e434d8cbd0f8e31849428cbf0c2e1c823e3c0591976023c5be855319721a6c4458cbc8aa7016465d84890aa63184a0792852ace245465f45538042016465d8489058a32fc144878d105e35543ff8cbc811f016454e80b505fa016465d8489004213143e3808f18c204341879465138d023e02c802109be023c4d695670aa632fa3e3c4630c5a1e5eab3940f18c11de64f187968e5732fc56183090ef10cae176917f0656505a368c2ed282d1a6e6aa8fd703591a0e55f88af1519184e528902f16dd180e26d84dd097628da0b6c16d03a9153e04280e289ff130c1858b3481df040407789448853403c8d6822486cb10a493b434b8c065122145c31920ad05a606a90aa81d318243e383fc80b3008402c80e905161f6c1a5816909fe13748ca836489ff102c20789e315610d964f1868282d30c7426789690026181c34083650816035490b89551352060c545816914f10d9626e8487091222421a5c4b90a9e03542668613114e0d2c205840f1562279456d849313520d7c26185eb111a0d9415f945c86971a6c34084dd299611ec36889a906be13fcab8834b0761184e25c86130e56130c2078ada8a9f12e42a7840b11ea4b4c244829b1123236455947dbab620a2a2efc2fd016a3f143ba85de8f1750cc524477585fa077c05a85268eb7077c3f745db8bb62c8cac293b48bb7292c49f8a9685170164010828b0bb627a445c828a8bb70a2c0748059151200844178f99232a2aa49138311132a1cca20bc339154d0ff606a86be851703a402c8021154a122414583fd0bb62a8a1fec02100b203a41458a89154a122425c923909ba2aa42058607082d0a2e5448aa5105e3e648bf8aa910661db4418828b1546424430b89a90d022cfc54d428b9f4212e44fb86070e920ff41458aa681d3246407445db881e13722a7c4dd09b6121c26188f481d31d6c0748059097200842a7840f16221caa2a7c0210bb61dd43c587592062153a3bac4b9058a18b43ba872b081623d418592d30fb62242395c4dd09b6130c395477594b63cacac68a5c8eb703a402c80210eb627a445c875b81d2016425c8021154a12243ba875b107d1dd625c877515461d642079031244e13523bac4b90eb70084162922709b103a641d87e7065203a235bc1550e9a180c2b8863e8c5b0c6417e81df016a3f14293892304ba09549bf45db8f3220fa1ecd4e51ac503fe52c852d14b503a641a876f10623e8402c802101d2103c07f86a907b22a9c26f8a4d0b6a23f451d86290c5a17ac2b0841793522a6a1ecd1df23ea293417983d914ed03fe010805901d2186c4188fa1107e03fa197c75b0ee903fe20784b9154e03fc145d1df149903a64188fa1154603a40f4c33906322a9c8ef8a4d05fa077c39283d90fde248c12e92cf25b903a655188311f4212e40748a4d23be1e64553402586020c6411a8181217a07a4307815308521abc01241e98632180c35b82250bb60344197419b820203be07d841681d30c640ef8725138a1fbc0fd82351365016625c8021098a066c074805909b24b7c24489e5205e0434187879d0f9a03bc98e82bf050a1a0445384c5205e3e743ee8b23061e07a469f40ef890e03bc478405981d2066c26284b9004220bc418883b1f3a3e843f3902f13ca103c02c88ad061213c427795512a362284262882f1f3a40bc17e80b511c23f140ef85270186177c60d859d1f76089426690e9051522b602c819b01d213144178f9d205e279420784b9004222b4479897b18da2654a5348ad80b2066c07488ad11c31d7c45348ad898a20bc7ce902f13ca31ac47f93bb181d0166ad8805891432de42e68b5880b3066c07484c5105e3e7481789e5081e20cc3b6802100b223cc18084c51f3a40bc6348489131e31b484886170d0226a4aa5855d18bd0166262882f1f3a40bc0748c690912066c4f2840f00420bf412c91c700b231b212cc4c5097222b2074c19b0042096448c80e8913703544d640e9962203a212cd5b104b2066c48c888a802302cc04c80109117008441fc0d516220cd46a74503a3c2080411444df8632077c19a88e101760334068895884b3066c26284b900420964354850309be136496f847b090e279a26fc8311f42465466b8cdd081e131425c893f1116137c5c482f9055e37b490a883f2235222e18c82fd03be02d44918fc50a4e16a4342871901860af43b946b985fa077c05a80bb0fde3f14293919d0bbe167444545039142096226fc93f170623fc5ad4259833600843ac903101d220bc4188fa104b20a24010419b80420a6c3cc819a83031c241808319046a0b9c0f290bd0332065c30780e7030214ac1d9c5cb11cd066e28184c5097200840cd84cf063a004c16286810d561ac41d984d9091227fc4aa8309098a12e409184df11364c742dd8b768767181c18e8309098a12e4417883b1f3a1f9c81781472a36030c8e489551419066e2818309098a00841d9819b11d620bc7ce902f194614b4652419b8042140c1d98753098a12e40cd84d908f6122449786b908464c54081922b2b75) (ReplayFast.packedGroup 6 0x4a44061894887b30bac46193bf0b520f4c31d863d040e1bd42c48e3b1c890b2618584c30ea60b24624852d188d0b2618584c309720bac27f945d1a5a17ac95588c284f70c2c26184b92996136cad58539106220ec7d087e729ae252c62482ef0a5a2c8c38c86530e2d0966185927083eb0ab4835408f82962f7a008c6952395001e0108007002248dc664847f0972335c20784d510661e4441887bb105e3e740478aa91312503c74082c9057a31b406195b7135a33745c483010b6a07a407a813f012a07d20f4c47f297d004600380210022130c25c81e9081e079c23f82c309aa2a24109d3eb105d079e54f87ab18c500460038021098612e40f4840f002211fc16184d5105e20c441a8f990f761f0c3b788c514c603544d68a4d106e16d418081e703e228ec0598a77046a19bc86f82af268907c60c6896522d502ce178815b016607c404a82cf07b1079e06a89ad0eae2a9490e91e111ba148c51d85e303ce233a0fcc19700fe072a008c40f098612e454f898b062e529c96f88bf0ee64054340882f106220d45eb80c30bd63e743dd876f1fea51f45bf8105020e16d4a238b1711ba33144f58011184107a655182c3198506ae8ef8bfa82ef477c5ce4007897200841098007246e05dc23f84d9105e20c47cc8fa1097206ac0f48b8923be1adc66e41e989720b0c8c281e9151106ae23f862d07da1c9441185a90e320af44c495d682ef48dc6648a9f02ee2dfc0d58c63205e1e6c19c8fa12add06ae18c86b7198e477c49f887d0816536c65481e70b0e03543048615128a44bc76b84030bbe144499b4177897218b46318703281d001e1098021246e12e4047800708fe0b0c26c8a6310620c540fc8fa1234a1a0434a85eb151205dc52691df082d05de531831505fa02d40d5864b055e08d49eb825901a6033c06f89ab02ee198c4f842598806038c814813f25c60a9a0d5c61b12fe29dc17980bb03a206ac2d48589295a081a003c7070d8a12e454f8bd7131604d418b825916fe076419c8cc723be16ec17a887d110a09ec3e78f9d1f321ef4a3e92910e661cd40fa81070216031429c864701321a5c414800684b30964381c0b505fa121c6548613817604fc07d8553019610b48e9455381a60a2e04080e284b302d417e8bd709b24d4c41980c30f22038c397813e842712e40108213246e551426c855304b20a2c55484b909b220c47d08b8923be33744178f9d1d02030ca078c6d13120c0c08788330f2204bc07a84639ac61824909861508063b5c0f38031266e16f2145c4b900425514161846315490606145818103ca0894068898288c712e416184d910623e8452691df154e20bc7cc882b0bd6461454483190d1220cc3b686cf0ca216f406a921308063b5c4a293370bbd09664178f990c5a118c12c95d68aa712e491b84d910623e844178f991f3a33246628a9f0aa648e445581eb23be318c0c68cc722de060415d460da3be292a109c4b9004248dcaa284d9106a1edc418882f1f32023c3838613198a2a7c5eb9239026a0c5c9a992d723f6318c06182130bd60854ae384031dae18345bf80211f42477c6638cc50e063084081931528f619ec99b47039f42477c66383010d022f5c3e187bb2a1a06c41168b1713ae23e4205858b1951183605a860c8c270b0c53193d91549183625c923709b220bc7cc8a9f17ae4d4c8fd80c30bd6038c20191530c7e18ec2e987528aa7331454f8b7f24723fd463142c3862e2622047caa917c20134664405997c22aa4026c31313110096177830b2b1a565428487df1f323e84161948080430094010919500b2023c0268703004a2464172860d04c2154c39584c309760c943ee87df0fca3e747d088050c2606b426d889115791de620884dc8e5718345618c87098a4c72381c02105360092306c30b06122b0a2efc1e505ae04fc4a280d1019501360108025009a25ec4b4911b0c1a177a026c021004a023c02c82e50e56077c05a82fd041216a402687c7249e32143818ac08e57077c05a82fd041216a431683ed0f8e493c2a982eb277630fa2a9cc85158251dc68e432ba0620b143ac4025811e016401080250aa61cac3ed848910360cac3bc82ed05d617345af47798f8e0c945ba87dd1f3a222c3bc8891898a241c817810513ca10444ad8c6e9117321c9628ac29037471c05a8d630eae261c37887ff887e3d823edcabf0e06320a395c55300b2023c01287c70042118c19589cf17322b0c17684c5263a2454643432b80b2023c341872b14a20cac546472b80b2023c9428b6f05da505c34dc1750fb91a0e5ca82ed0d05154e02c808f004a00842a9872b259a133c3e380130c0e1a0435586b113fe098434d86828f8f0c141848a8c8d371224192895f0fba156c7ce863b0b52493c64292c515811a0e55f8c83098a180e184931c8aa7130c185855309760bbc2968683263a320a2a9cd19190a4a1456040258042154c41f80210aa6137c0478059058a00945cc89dd15860bb43019256804b00842a9808f004a0bb434d8489282e180e3f087910ffd0096010855309be023c02c8b9514a21224144878d0fba0094a6b8b5e8aa7023c02c87c70eb240c439584c306161f6c13086030aa6222c68b8ac10822206a445c4bb0a5a46c468a455380b2023c3ac90310aa61caa3edc021009b1d6c0268fb30d711f1e04780590042)) (q (ReplayFast.packedGroup 6 0xc6c20785b525be20c441a87bb0f861dbc0598b1709a217bc5eb8b2f0bd64db43a395450bda33122f7c0d5031a485a2f6c4c525be20cc3b688350ede20c43dd85b5081e0bc425c957b26a6479459781070216031404c85eb0bda17bc3b4874509ce54522fbc301153e12e43a4921d1fba148c1a484552a8a503c63145c7898a477c47f887d110e330c7ce8805205e16e49e38c628b7312e4aa284d885932bd416445b7861a25da2d6c1671f5e3b6226bc70b063a3ec40ef82f71302469c066805f24ce24da0f3c4b903ce103c66142c98592001c01084d7238e02d425c84c108fe13644198791095216b42398d6301ea4d442d7cbc5009a2a222d6c4a9016a130423f84d910623e8417e88b70a1e023c17987190e9616a410482dd2729135e6318a9f061e318c25c8a9f021a135c1f68ca885932bd4164450f97be0134553432f86362552164c2c9238e001a164c00700420cbc17e82c9097212a44a893c708e512a653b804d176511ce25c84c108fe13644188fa108e601345ef88ff17b511ce55194d3154d0b2605a84b9098211fc26c88330eda1e440478d6301ea07a455282c901ff03fc2de408f898211fc26c88311f4226cc0268bb3011e2f72197cbd718420cbc54f86a30636131423988ef198e23fc661432f953e551466280b5097213149a984d9018620c44198fa10f2248143a08cc68593194433b86650d9e1a04280427b865e01f207fc5d90b8e143c8498504800f03fc00384b900420b2413d84a9098211fc26c882f10763e743f395cd14ba320454c44a997460bb44928c91064a1f747ce92c515990ff623f903487a30bb41758b6a84f72bd423884b904f6130423f8989206a0bac543427b9896574c13d42c981fe001c25c802105920f441d984b91746574c176891b166a4bc469743d18042001c07f84b907660b245d18c4b1236574c1e882ed0972546c59a87df0fca34bc7d0880523be4b7c69886b71a550f4617684b917fa242c3158b351a624094697840f067234aa164c4b905920ece260847f0dd10cd64dd951a859302d4ae9891b04f64c54625427b85d612e481a848707da33c20c0c4d910761f9c43f40ff800e12e40c0847f25a620ec3f3830b059203fca1984b908fe241434a82c3149503fe0038181097211fc969883b0fce1b4413d8235000e0b240c082f9097211fc969883b0fce2414344868105860c2c19a80ff07a2291c18c83f1217a0ecc28143d1864a0bbc52d433589724b4c4178f99118a295c07fc0ff275a296207fd2f10616130c07f4181859209ec003830b098612e40108181066a0f443ee87e51f322014a40873525a64b7c4a785eb08f657a21e8c6d109862e745b892df105e3e741fe43358616130c25c83d10fba1f7c3f28f9d1f323e8440294810e6a4b4c34085eb08f6122425493ad082e0cd40d544a9991a40bc4714417882e18ac6478b311595105e5b883fda05e294a1e8c4b90da22dc45918ba1275a24f4a3f8904866b240c1fe418184f6001c010818107a20cd4978875687a309ec003830b00420f4424494330b590f4611a82f906160f441ec8319217a12e448284a90d02140c1f883b38eae19bc157948283030be425c81810fbe1f947d0880525a612242d691df082e040c98a947b0cf60eca20bd2f11a59060620b818109121b442d6d2f1173d060617c830b097246942f584a90e124eb40c08b5117f20bb427f44a989720c2ca19830b098626945d041ab83562d4220bc4b91636251c978947e87b350cc5a843d189722c6c4fe8b9c877f0bbcadb8b48866b130c25c87dd0fca3e64402948125a64b7c340847b1c9e0abc33a42c995ea09ee003802104f60b2419a84b908fe4b4c41d87e705860c2c1df878b097211fc482869505862a0453a840f117e137c52f43bf897211fc482868905860ce4541433585920c2c26184b9077e311420788bf25be2ee4417883b01aa3e743f3943316c20cd4609902f14f90efe25c83391386311a164c30b098612e417594d728ba13fc81a87dd0fbe1f942f5847b08fe121c7ce8f990f761f0c402948125be1a041648d2719d619b42de85a9158e51dc483929113ca049c0618bc91dae4fdc59c823d09aa254c5ce42c9a9ae1f747cc94810d02130c18584b905d640d423d87ed0972130ca6b87e5100a136c175945d0fba3e64a40853925be1f7c3e1830b206a121c23f87e709fe1c1c5008ced07da51fc5648135120e041c0938417059208cc321951c8593517429c8707026a51dc4838697020e219c43687d710a612a41df83d113aa17da13dc0070972008413d847f25a620ec3f394d7120a1a4c347868905862a1425c92d310623e8417781d10e2e16b42db865d10be22a43ae427b8616130c25c827b0592103c69489fb188a0bbc29688c329ae16b42db945d0fba1f7c7cc8fa129021c5c56385390caa51dc41242c984f6102c18582c907b2312461683ed2aaa2d821f6c0b505fa184a1ecc27b08160c2c261870709720baca6b945d206a1f743ef87e50bd63e747cc87bb0f863e84a40853907b20fb467785af191e40bc56545af8b0e281c5d0868108f62b2c09a81450252041c093841709aa2cf41588bc9010a378c92081d489ab0bac0ad948b059e092a20bc5af0b720f3c4088645168d0fb646191df0b52258c5c543d9861602d417e83d919de02ec2a98acb027e) (q (ReplayFast.packedGroup 6 0x1fda1a4c5d3016a18ec07182c983ba081a160c007004a12ec24d82c1158100468c2811300210b0601080071a1211fc08786dd062e3e7480e87dd0d121a5468c8c8525e230fca6b8cbc804b008400380251a1607d44178f9d069232fa012c025000e0b0416493ad076611fc48286890d2a079c64143b3804a0b249d682c1000e008468384ff05da56745c842c98582001c0108339059211fc0fa890510761a243f394d718790b2661b8d0705d613fa012c00700420b240128d0b03ea0dde4178f9d0693573456140258592001c01080250692001c010837708fe0b0c482869525e22a321bbc30b0986342455c82ef263a4bc463e43498042001c30d8349058607d453d883b0fce535a1a4c30b0986272c6848c3715720bbca6b88c3206a517448387dd0fca166c24381271f32201423e948109b6196c32a85390eba3b4a012c30b0986009423f89050d12269468c40259a12009468342c9800e32fc160c007004232d41618a9c84f72b040a58abe84df12243b541aba106240419989ee834b144424a884082ef0d04303895d0b96144c31c408f83b208bc178815b0b6e54e43e5400789720084003808f034a09bc0d5827b0fbe1f947d0880503ea05dc3f288050fbe3e843ee84a9097207d41bb8aca84f70084003808f034a09bc0d584b904f613040fa882f10623e747d095cd058250e43a382c91fc64d3c99542c18972223c20784f10bb64b2c160427b84f61c443a38fe3076509ee13d8b23205a0d2496583bf098a2a3a1a4c90f07b10b26a8d878a84f72e842778aca82ef13c40bb41ab8e9612e49ca8349261a4d3c181827b0fba1f7c3f28f9d1f4220140fa81ab077a0bb431582c91596524c2698416877b294c9628b7084f712e413d81f5131220c47d082c11646183213dd00104f50b0652d8b1b05810ece487951b04f650e45b08b1b177109ee5d08b1b17f509be0d2808f000e008413788c9097222f419487dd0fbe1f947d0880504f60dde7ce84d1097204d426292c509b64b7c26c8c8b081634a423d831b0d4633ac38294c72ad61d141e786511026424c20f95290f5d09ee56384f1159507d62608a0e834b023c00384b90042069413d83b309720af40fa84b9173e2b2469382ed081e524a15ec3010e9218142158fdd210e19240a982918a8e18fa13dc4b9116e0ecc25c827b03eb0ddc0fa8ac684f72b2469384c52b624b7a0d2c08f09720ecc0d2426f89720eca0d2c08f000e008413d81a50eb23f8c13788ed081e2e74694862b17ed09be1378b9e834b0084003808f04f612e41488489034a1d8c164852d249e1314abb41a58c0a134418d8425065a255435981a501aa484c39482251dae100c91f81972aae15f489785230a4a236a0d2c4b9121e06942628acb14d218ac52942919a5a2e7c50c8ac884f7471c05a890f057a09ec476840f1a521b54563427b816a0af424491c7121e12e413d829108160b2429684c507da2ab2164cacb281e323a148c48909ba2dd441782ef1f3a23dc565427b8c0a134418d8291084a0cb431d86b304f50af68e3890f1a5a2b2417784c5263a56dc6468d2706360a4447786050c761acc356827b946a1a42137cd2d0c562fe20fac40f11d904262608b34813317fc00f408f897200840038099011e50e4aa281090982136441987911062200441788151f3a0b2408881f511e2103c13785b504f62a24552811329d61a3407a845b1ac6129c903427b800e50e425c88f10042551426084d9105e3e7413785b5081e047c41a876f021e3a0497d80c30b5e31a446e8afd262a03f419b818f242d09be52692fb16d907d6047809903cf08d4081931520d60ab42a641118e9220b2084c021000e026404794392a8a0b2425c8a9f16fe17dc66284c503ce330c26c8235081e16d441a876f11ba07d458b4099811e0b24003870b0972008417c8099098211fc26c88311f42042418d823502220abc4f786a312020b8c0399071023a513413783f10ca2143c2d2871323be4dac2d88b8282230084003809908fe12e426084d910623e84084832f04f6293408882bd131109ee3ac84b923be3f8c2874111970e56dc5c14109897211ca04cca9f16fe331c26291df127e0bd4adb887d110e102c6618f9d100a32a481785b925ea318a047c2c9000e12e42e384c108fe13644178831106a20cc3e487bb0ede1e44047845509520ef45518aa5149a29dc45a840f0b6a0bc446e8a3b012e298c06a90910bde1a04544921702264cba04bc5b523ca025404b80992826358c07a812f02660444084827a877b001c26884b90592171c260847f09b220c4047845510661e44400882f102a3e740268e81018611745ed840f07791176087847f0982424430b845c880303d40f443bd89720134087847f09822f6c5a681e90b6a03d46b1809507ba0ef4253840106a61162254c30112a1115604784b90b8e130423f84d910623e84164800708aa4b2c239c82311a6477ca078a4c88ab12e423984a8811f171c00384b90042023c18087491fba172c1a4939308aa047c15b934d0b5d023e25c85c7098211fc26c88311f4220bc3e482c9000e1814047874b261a4dac9ca90870952234c18186811799023e260847f09b220c47d0882f102a023c4d980d52122043c22ec4030d020d4c22e45c78592001c010898b18422a7c5bf84c50b8e331c2fb81e71986) (ReplayFast.packedGroup 6 0x2a349ae897105da03d41358b6e839f31f465a83051572131498e82ed262a02d45c841818296002c003802105f2073c260847f03021f1c0fa801d15824c744b8826101ea4b1a0facc850cfe2a320e7cd0918fa32d455c87630e45052e0a5802506022544003800b0042073c23f821303ea304453d8c3d04530ecc24d940e83eb07d43e38d6b2a362a3455f87dd045e1f248c141f5953a31845998cba839f31f455c8c37196a043426282eb120d052e0058021000e052c23f81f503021f1c0e742138226043c54641f5982229ec4658c3e839f11fc2608d6b05d6487c81a41818f2e2a720a5cd0918fa2ae461b82f3021a13144838cb4812712eca63400b8126079c00541478e920d0411484e90691002e04980250e16001c010814700162ae454e8ac1243e2af40fa883110763e843f381ad205a29447d98a668017024c11a82f9004a00840a586a313de24041578073023a41c400594270cc614020a5c4c5028e0094003802102964b2c0c041b1852a03f20c0c1cf1f3a1f7441781f50976559c5018309101d052e6848cb5102e341a0a3c093065e0092049c025000e00840a583010302051c260847f0362127424d849f04262a7455e8951157e0ca43ee87df0fc21f943df88150eda201426e841109a203fc52880930bde42441688a3c81271f0c3dd8abf14f62a7418d827714ce024ca8681d9045a091413d86810e8a099c2f58105042e40dc22c427b85d6257c3678623048d099e18d874525ee0aaa122c2eb034e157c05982bb12be187c34089e081ff134405a80ff1ac6069421c82d8842700940a5830112a200840038025029606040a3810f0362126c23f84c1042642442f78681203a116c1848815197232ec58a88711609084e0108007004a052c0c08147021e06c424d847f09820c6c13b81cf0f361e7c3ce8f9d0f761f0c3e0879110321f74417845b08b21374340821309a21d142f586110c1609146b584ef16bd091660f8cb917aa2df42088313006207642de82170b5202cc81b4213816a10046b141cfab9a432496041b18042001c012814b0302051c0fa883b0fce06c41948a9c836300840038025029606040a381f5105e3e741098021000e00940a58181028e20bc7ce8e810186205422e4147860232d455c8c371a0a0c2409a84c505d6546c3ee87df1f3a1eec3e18147018625446838489166a2dd424e84110ff606942de80ff0b522e440598b2b036217bc5f541b1aa361f7c3dd82eb13aa54340ec82672916091438a41a58cca19dc2824181928200920a5c025000e00840a581a5030200840038025029606940fa882f106220ec7ce8fa10fce0b0418881ad03622a74528902d0d72299a0d8c1f5105e3e7401280072596084a0d2cd09196a2ae461b8d0509760bbc18484c504de241c3bb91b1028e40d46838b91018611ec24381270d4602d417e80bb19be11f409f865121261fec4a485010aee02044ba414b804a001c01081a50296060625d921f2ace35ac61f414b88fe13040fa882f1f3a0b040a586a30e964aa41098a7b14ce2a74179818082970b040d8827b0296573460f41a59a1232d455c8c3709760bbc18481cf098a40d468384870d461d2c9b58cdf0bf217fc0d2427b84f629ea1a4c5ff0f650c4655e95cd19710b0656095cd1979084eae6804d17a906c665d95cd157d009601280070042342c65f81b115861cac6b582ed18822bd45cc41b1804a001c0108d0b197e06c45618d6b03ce31020d8ccbf08fe130468e83771341009601281b1000e00841098348802311fc26183110d2a004424d92bc842711fc261800704260b0424d83bd077e004454686dd27b63e743ee931509de02d45b743bf94f64f6c60843bda7aa35ac5464349996a31f455c84c3166106c601281b1077e0d2400382c103ce001c1de8007079e29ec36e83d99f3a1f7419443cf8602130c0038d6b29ae0bac3ee87df11a2407c7cc87bb0f86299c2d4948109be1a0452888fd016628f21decabd1ad630ea160c47f09862a7465c810f0dba0b0c9c3879d093617ac2f8881908b20b045ea4349877e06c4003834903ce0ef21dfc007004a06c40108d05196a0efc55c800700420f3c0f38c36879f0c2c18084c3000e0084a6b82eb0fba1f7c4688f9d1f321eec3e18beb028e137c0618b9103e2407c59585a901650efe0108007196a0c2c0128d050362130c6838757091248743288ab90dca2fac26f8b9111da0bb4a19945d0fc218848bb4213858607d41098a8c8363001c01284c3004206c424d84bb243e345c684810f0dba11fc9c3879d0bd617c440c8bf108b20b061a985148363001c01281b105862af456087b1153906c600380250042342468287b11969009600381b1004a12ec68e83391a360084685847f09362b0c08783b30582321a1d9c30f0d1a4072160cd0b03ce31046b58cbe83630b0419c82c1004a008400381b108fe0d241de81e72b3a1a0c1d992b702262a321dec3bd157e2d0453d43bda83a35ac61e43b3a7b650746414349953a507465d41b18602127c24e84991a0e2ae42449285062e31f40f38c37196a535c17587dd0fbe1f8c3f0945d1f3a3e643db876d0bd6051c39980c306922fac0d8855b076654b436943498632251423141b183ce17ac061834917221a043e187bb186e0c5c18084e103b2085411681b111f22caa1d9c55b0c6a)))) (q (q (ReplayFast.packedGroup 6 0x61c0ed90e68433530410994330fba3e7410c93c1083d08662128a908427530456a8c9918a6301409a951b05b207c63ee84a32ac906960af82e5039e196418085b505da057c38494330fba1f7c7ce87bb034a08d433782af284609b418c8159291607646028a6b0dba2fd20d2c1cf0cb250cc3ef87c30f761f747cc8f9d0b6a0bb40af81a515aa2b1453f93cd098e02cc5358a3f01aa07c20d2d2c1030234946219291018606920e7c4a902bf073c0af8ace839f084c10c87570b6a0bb41e681cf02be478490e85230bc6167456894c106461f8c3b794130fba3e6456a8a91155e10ac8f58ac5135229aa122c2b7008a075210cc15f15a20f342da82ed039e4cc419187e30ede504c55787dd0f922a4410c8a7f048a185c84880d51352105a122cad126622a4417683230fba1f242da87e30ede504c557821914fe0914535421989a20c041179183158a1c841af8423091e115c23741cf82be084c0e78ace8427057c52a41cf82be2b441e685b5039e057c19487e30ede504c3ab91e1243a148c2f1859d0b3e2b54557920927c62b120e7c15f159e057c52a815f15a2079c53f83290fbe16d40e785ef0f861eec0598a3e839f16d419487e30ede504c0e78a310bd6189c2ad855f14d62abc51f892906be021404a83b9076a10f46b141cf86521f8c3b787e10f221f7c3e187bb05da16d405988cd14d62b14241809682bf073c109944b04261d5c1e6815f05da4d74416821884d33494a3b8c888433353c621421382be08640e7815f04264244340826916e62d8c1de935d057e46aa134c213039e057c18482ed0b6a50cc9ae87e30ede09a4848861701aa0f34a0983bf0b9a33a420bc4fb263e178c9fb860e877f310c4d48c2e8427073c0af821316e62d8c59884c9077b17345cd421385da4d740af821304d3313c2e68d2084270c24a1987e30ede0bb49ae85b509a2504c10985cd17ea09169e4892884270c041e681cf05da4d740af8c43182a30bc49980c304d209120e7c2130eae057c1de8213079a073c1df8ba71756507441f8b9a877f084c0e7875702be0c241e694330fba3e74960883f0632310c17d8235077d073e3ab815f105a073a0c0c18117e9073e5dd8b6318a60bb40e743bfa17a140a109c15f042608665d28c4d05da4d742e68d1e8427057c184821316220ca43ee8f9d2582079c621421382be084c0f38b6284270c040af830928661f743f18f9d0ede4b040f385b51776313c6218929282628c404a8c2f0bd604fc1af86270426156c04290fb0771057e1e6824302be0adc10c87571ad6478490e820127623d9c6a7948f191108660af821906120bac19287e30ede1f743e48d6b01aa424430b8681130a324c5b98c95191216d4a09938b18e5086618482eb064a1f747ce815f0486086409a89e529ba105a10cc4d1048604d40af82b706120bac19287dd1f3a0efc02282191b26300416c8c9484330f3409a815f04860adc6b5818906120bac19287df0b6a521c10c8f012a3e364c1af911f0bc63c144c9824703b22be21dfcb5316e640bc08683be84330c2417583250fc61dbc3ee8f9d026a16d4a098be518e640bc25182d883132fd46448b9b023e4d246bf82d882bf057c18c82eb079a0c2438481890eae0c943ef87c30602478490e86650402194429180310e9e1ca42ce822d0476093c07a813f015e1aea0d2cd251a3e2e6c265873328fa47ec2da8681020a17ac0599447166d06260c4815e808b0c048f3804483130bac18485ef16220c946b587df166e347c5cd87bb0f8616d4059415f82be35ac1e681891a9e2fd20c4c2eb079a353c0c0cd25039e347a0afc30902be2ffc5a98c010b6a50cc6b587df0fc62fd43dd87c30ede28c405994130bd62be45f2862706be02142ad8a2682bf09dc18481811a662e9c2da8b1b03b21f743ef87e31f3a1efc3dd87c30ede4b04059948b1a42057c51885eb165e189c10b8219081a06220c0c18108fa28c430581a50b7911f66b58d1f173616d423e41818b520bac1e683090e120c943f0879108fa40c4518871d0c16178c2928e830302214449d84a488fb0c2417583250fc61dbc3ef87c30f7635ac68f8b9b23ca0c040599413012a2cdc674813f010a154c07180cf019511ce53591810fba0eca231cad116822b1216dc2db08bb0b8411c868488ab1d2495480230a8e517a011c34100464aa221cc94d064910ae1859384884b0c2c5358a550be20bb40ec89df0a11107e5e590191829105e5ff8ba5189a0b64649440f81aa4eaa205c5f11e79100618d94f087e30c6c80190dd06661d12109cc4f04262bfa1e7c1e123a50efe251959a8427157c10943bd905a31321d9d257064a0c1c5354377a7da477a1b2c40d0aba18921b0c0c320f10d2608f8e98867b15ec2e78640865f11dc4f8431186c246da16cc307045e0cf458d42d1a052030c9ee42c1845e138213dd41929ad05de3a4817684d73edc128426785b60d92130c0d10c2e4bca122c7271fba148c2f1859d0cbd084e31383d71f8107d67b98f870722388a0e7c4cb11a106063858a310d6a12b205fca0b05c202fa0a7c0bb0196468c00d4021a93e247a005c0250296060400580070042073c23f84c12872084c0fa8245262a02d4341868d04c2126c1d9845b14a22074176814e84c30c14a07903505da2942122c47f153a08a465d41f598c2) (ReplayFast.packedGroup 6 0x32520c4c21319a105de178815502ee2a442398aa082ef05540188135133650746328799031105561d9803105a205dc2148bab02aa1adc1858b6305d60aec21c8a5488530bb401882d102ee055435b8045057619642158429290e10e4629442988722d12168c2d107672e040aa8031008a0ce461189d916310b46168833900610b460aa82bb006201144a080c905a21e6421442d188560bb432c83b305a21f72215ca3f290e29fa168cf991f3a2bbc94882d123f50326064803082ab05544de803088532d8c5d38b4117350556018804508520ac42c492fd02a910a6214803108562a84666941d0f323302215c429006210ac5688a7f16821e64562442b885200c42158bbb18022d043cc8bf4885700c42158ba716361f747ce87992b9a3482215c031283a10ac3cc8b9a88575074265813506161c1c1768b1b09c24e84a2e87dd045a17ac10a8f9925ae1a043cc80c316361f7c0ec8135188623e4201858b10d24a7c24b8ee4885300c44a080c9980a2eac56a80c919a10f9e01882bd19a22eac064cb1b0fba3e74ae687991a4900c60648031199507e615881f885b319b414fc49518f5098677f91691d6100c601880c91701075e06780d301520b6400d408f97ea5074600403180620324550808f04c2319466893db03ad09d69fd8cd084c3079c0474201821e4e1a047c0c9006233445508c23011e3194059c8991982266c1728ccc811f03240188cd1011e0b9405941cb831a0ac48b580df039502ce18087091a9e025e1c3856e811f2a84611830119821b743d088950f361f0c3dd941d199a132c18b901f0b521ccc8fe80b30d022f6447e8b18806303245c080c91542023c01880c918ca50e4666809703af17346604097861e0bec97d868d2a661e6c8d580f5262a20b4a3d87bb045a025445d408f83ce00c60ed80c917020324550803118ca04346118711011e025c6668fdf12f6430c8f0921d023e2bec10082751d41025e63282f116663304267831d045e0c3c09a86172122035421482270d021f340eb88d709461f4a047c0c918ca08bc086830f196e16d4178813517b207640478b190952333415b80970f36216481781412826128c0618cab0f720214a9b409783b208bc18782f1026a364c3b240318192308c064803101921c4404b8ccd1fbe430c8414097812e2c446604097996e120c08785b5012e1e3c3cd8859025e3a04a0980f5018632ac6b180af0636185c848921704c20a7c21b40978b6a1eec3e180b30bde2c62018c991196e2f642548ccd012e00c4660415f8dda32aa04bc3130b6a0bc496084830f361e7c3ce87bb0f861dbc3c880b3012d03260648acf01920f9c649815f174a34dc20bc2ed28ed0f9e0648acf03ce03240af8d3706163134a8d80c902be34dc1f387dd1f3a1b741448d1e82bf0f9c064815f034a34321f3c0c9159e03245d28bff05da057c68683070e120c042b7928d25820e1c68f43bf8902120c679434f82b628fa0c4c2b70312310a16cc34f07d107bea45864d03dd090626594bc834b134406a94708193057c384830101922e4c2b78a55034a2eac20b8b7305b22e9ca0e8240834b0324180815f172629542b780f50e120694120c3871735069618492c11f3a1f7446a8ba72872546c5b140c986021c2406481a50ade02dc32c94330fba1f7c7cc87bb0f86090456a8b27070e45542d485c5158a131c8c29209279a1cd43998a9115a229ac2f5868111fa035476b8a3f047a02cc00f83e714fd0906180865928661f747ce856f0e124b041208387269251f46924241860215bc3848241070f13341c3424186021964a1987dd1f3a4b043ef87c30f763e6405b856f05da34940c092d723f651f494886810bd604140618b2701ae3f24a2385a9032e2cdc29580b3188506960af8abb0192057c689830b05da132c277947711a21f7463f8bed1f3a4b04681804b001a20fa064c1a50482032438483010ade03d499882ed06421f843c883bf084b2a4456294eb12a22b42064c301048215bc0d282ed0e1203241dfc4cf070f02dc4e040c9860215bc07a80b726624d2406483210fba1f847ce8791258204bc69083c120664a7a120c1a526620bb40af8abb06421f747ce92c11a0612a4687824117da185c84889a90d02338424586e68483057c55d81a518fe4cc417683210fba3e74817810d09464b04681959b0b9a30e20d2c1a503b70c042b780b70e120f042688386834b057c55d82ed26ba340c018ca310c22182c3848e8300620f2427a824082bf069456781a5174a0bb40af84a91a6e076ca3b8c9283b7057c0d284a91a6e0c045d283bf0cde437c11a82af03b616a41368bff02b2107e0ec8b1b2512522a1dfcba5189a34dc26582ed039f241c0828d6b0b46347a0d2c1a5039e2eac1df8b7314aa105e1859477021a4f0437282bf270e1e745a985eb081f1f342078280877f06940e78bab02be295416cc4cb0dca2d4c0ed8b6305d635ac4838b9b043304142d141db846a19bc1578863290506960e781a529820bb40af81db28661f747ce821905b22a4421593bb15890866a608ad525824eec69241dba98216d41768219041a076ca1987dd1f3a0b64548842b077b0b9456242d9a7824b041728c8883b753041768ad51932314c09a810d2a3608bc4da87dd0fbe3e743e487bb0f8640bc0a082810166128c2a0805b0f9e)) (q (ReplayFast.packedGroup 6 0x44c346845a848b0abc35183f084334a8c01582138ae6256a108c4870ef105be159816f2841073e34e94aa8323104495f418989820c1417784bb07f9060605c85d512fa24220bfc70505e20764189917d131905de117830d2a1a1e2207cc6b30d5a054407c41758e961a8c9b586fd0bf217fc288400984c23ac42ad8e35001249ca0afceb702f626ba0aad2ff0f4e17220a9c3c107d641b47f54111892a0d1c0889032828f16a48df411187860fbca308c7a81ff0e1c96d40f987de0fac1a6891c813f039c04f406f80de100a073c0e7071e07d2073c389072a0e5c70a40b386361a8ca7185008163388c77883831c31027eaf08e20804329541a78a7e802f005c4888020811f0efc94f8d20811b51b4655404981624c6201dc2dd03c61f52010c02115ea005a010c0210076308c00b84df15423194024869f01663342024c01709be319455091c704e900ee010803b002e1a7c05a8d6303be1fbc024877502fe137c99882ff1f8a02340478a7f18a604349e0938728ee1e742f582bf081d023e00b80b503be1fbc0ac8d6301ea0bac117824b0f865272046c69f2662077c60a8a9119320bac1b183251ad606443ee8c8912a6536c3af82668077005c01081df0fde056426f9331016a358c07a803b011a261c328809f02ee29fa046d1c7002d00ee17f8c1505d60c9404f87df0ca21f0c4c3824b045a2302010c021007631940468017086222dc666814715410236010803b17b232dc6658c65002e2a84086808d11921b04668408d99962a846328ccd04ea3194611830d002e02d46b180f5154254cc66084d1021a08bc0af808d0c321e940aa91330f1a1e4c247843f1f3a1f243b78cab0b7a0504140840d0b520854314403b804200ec60a808f002e10c445b817701fd023e60a8bbb189a005c05a8d6314fe03d43728c53079e23242688c4f11aa310c7ca87e102be023430c80cb0f221e94088403b802e00ec21880210076005c17588c9011e35ac1728268811f03e456a403b8076005c01093270ba602d46b185bd040e03d4073403b85d6008400b82ff016a358c07a803b15a229ac548887f045e1f743f083570f222b5421289d102a900ee01082b7011e005c0af93271ad6546c01d87dd0fc218643e4879102a605520afc5d90cee16f20aac0b51ac603d41e7808d099a044406541538d021e944c28c988223108c0b994c508f100ee08f934919122fd46bf959a8043005c01d8431004103fe00b85d3016a358c45b898714fe081c07a865901cd008601d80170ba602d46b188b7130e081c02480211db5039e3288159013f0bac13583248077039c55080e7013e00ec07ccacf14fe29ac17588d1098e0ef2073c09f0076039c5ec8ccb0be24e1c082810f0b463302073c03b013e039c62682eb0996073a073c4cb0e5a1b945dd82eb1ad6241c10c8180813f039c55080e70076005c05a8d6314fe118c1e7809e81cf00ec0478cb70e5a2f6466591fd112a1e84449876f0be233343ab91e10b5250749c3929106ca330408280c302bd023e07386e51776023c34d94d681cf313469994d716821f740ba8d1e807700ec073801705fe254456a40e78076039c4cb8cd081cf0c244cb8c5305d60c843ee8f9d25820b940c0403b8076334407f80168077005c05a803b002e03fc56a403b802e0c2401d8d3b189e546c3ee8f9d25820cec690403b8076005c1e78d63013f03fc0658423130e046421f82ca8077005c6b180f511aa03fc6924031803e00eca3340218ba600c407c8677004100c633280f880431a4423b8ae6802f008417d8031002e027c018802102220624a258a54813f00c404f874d00420bec931409f81ce027c6328ccd154209140a3d28519a1027e0738aa1199a00c4010814719a2507466081530b7a172c04f86af0795054e33c8667013d039e0c4815501ce4cc41768021064a08443ee8f99233e0a447cc919f0e5a0bb4109802081cf0bb4010803104f620b4018933100421d241928ad519321f7498e810d0f9212fc30480d503ce47644ce8ed703060f1c1a582870502183c07381530d0208b4327427b822230120aac155266250cc3ee8f9905da08449ec802104f60a462e68ac484f71cb40ba826882ab0084018827b243a19e433382bd02a909ee176802100621d2456a935d0427173413441e78c1216aa0c4c1e700410556010803115aa2c6c3ee8f9d2b9a349404fc4772442027c24240c98ba21d241a089430f460b4c2ff873f0a8e18da011c0cd247d00860188339004205540188ba716e62d8c5c08a5504f60af45d5402182aa0adc022830100620624010842b004603249574177989e4a1462940c98602084c011c7490c0e008c14892a8804305dc0c481550062308c60a8aff1776313c53f932705da0434010868b057a03220bbc155048a03240bb8ccd18022b4464a81350581091615e8030831305541808031031209141688c531846305420b8a7e85a300c40aa830103120914109c2f105a2084c17882d107662a843cc84628767266ca0e879919110b466688ad51a763264599879904d1091615b87490046115406f834a84273334108cad128ee32520c4c1550312308c60a8bbb14fe2c6c3ee8f9d27820f9a0c4c03102aa0adc0c4921d23c219dc33285bf003e15d412292190f0a18fa0c4c2f102aa00c43a481890e0e05dc6008ad10422) (q (ReplayFast.packedGroup 6 0x882083c12d0582099c0a1800b016e131489082191c5216a418182eb020e23444888d288607311461684112571041e3838313098a04d40ed82eb066a23443ef890728ba553c4fd8b9d0216041c2fa85f3018a107c1b2950c8287099c0058d6b2a7a043c7ce93870fba17c458d814312222d92160c4c500160c0c10c800b016e330c8908e290b520b046544303801602dc2628267058654f4087847f09361e749c388190bd617c422c814306a6358c20180fb03ad0886a5c8cc6825b002c0ed812d0192105c1ed8d30825b099c00581db025a088418183478432312a181c00b016e076c19a87e5100a084610c81db1a5638a41088cf08443076c66e941b199104b600580b703b604b46b58c59044210447148c34825b002c05b84c503b633746b1804d2a7a043c23f80f509361e747ce8791103220bc096845909ba38a41c08cb284df12ec261826e8503503c60742218612237a050c31d016e0bf419880bb0eb6077c7e2819b233a088405091c882a702dc25484d102aa0a040a941db8606076c00541e988fe1f440f4430389a2002c38582cf016e2c9c0eb8feb1606434c439906c85ff1d6481842e98a960a9a054c587113e0d1c24a8845076201ac0549033078a528215ec0df005d0a8606a895684530b54aee41898c12079c06a95ca828733546b58c56821340cc1a3849507861444a2d40b98172177417f8fc48193002c23f810904ce08a406484bb016e062453b810f281e26240268143181e0c0c0a580c30c0e177c1134189801602dc084847f0982032425d84d910623e844178f9d0452099c0c495cd2766531c53a86510b520c6c72c91bf07d60d3425883c301f225b404c8744819308a4064810904ce002c5428c292b9a3e743ee82a118b61d2c15e840f02962c6c5b442a1a6ba235417486c284530424133847f098208a425d84d9105e3e741508a770dba30aa150c47f098212ec26c882f1f3a099c17795cd04b22a1a114c10904ce002c1148a77185630a4a0e905d184d08a6084826708fe002c260822920ba2a1462e810f2b9a0b0c9c3879d1f3a126c2f588190fba1164aad835316d22c6c20180d5029508a6005810904ce08a462e8a8726ba24441e84229801602dc084826703de5074a5c8c5a83df02dca5c8a848213042417984bb08fe002c26084d910623e8438c81138b522c9a02cc47f0982136441d87e7066a0162084c00b03de0a040f7800b034a11340f780c9001602dc0848aa707e208a2084c1ef0192002c05b84c105d635ac56e8a71060e0424a8d849b0fba205408983f1152d0326064800a83df002c212905d0852002c0f7842520ba02dc00882a118d62a9c18c810f270e17ac2ef92128543004400581ef1262109482e824308fe0bac6b58259152e296c203824112720efc1ff41ef884a002c82e8429084a002c82e80b708fe13040f78bdf154e0c5408789890dba126c3ce8f9d1c521e4440c882f1962116426e8381026107be00884250016417405b824308fe13041758d6b04b2535c54b8a71093e1f743ef955b1f321eec52d91cd164e45547f581d909c21a042e0907703de08b4a54801f077e15c40ca82a0884b1094213842999ba35ac5704427884e2a9ca0e8cd8884f35ac5a08adc884b002c20bc0b72971103e2ea940b0301101e4988589031a0ac40e6826120ee39621ffd4871d720ff637b8ec487e30c6c07c832c87df16240ba415589a20b3c0eb90d30c220552134c26914d90426183810887cf2a8c5028a62879f0bbc8da41138906044a1c7c307042d039e23d80e684830604840421f86120e3a056c4c50481029e0a58bba8147029c1e740a1843e02b2001c0a30006028216bc2d729b5054e1e082cf03ae054a1e5d1df22de21f21dfca8502b629121dec587225d0ece18091e10b8a15aa1c7c31706262f821c3ca81150e23140a54281a4220a0215ec74b0c0e4aa434c82bc870703142fa85f306cb08cc0ae4357a5b21c621a7c4ab0a2d0d2e92d88268683056c0af42cf884e0b3a114ccc719b208a4635433b8e521a1217dc4cf002627dc30393050c7615f417d42d1a1b615449f041e59d323cbc2298f4081a31c2c18e8fb105ee230417b81df017202ac16882090a4e034400d40cd9f3e13ba04ec781013902ae0f280cd01550346068845c85f70c7439c86ab05f50ce606a85e8861b0e047c042fb8e524cb2060c1df018105b6041816c84af19f412b874e85cb00fc8ae42d183be0bdc93341d78782075a167c70b09a2101a166c60508050b2e658841119a9001e1e6800682a7054c20242c188224a6215ec63d0c7e15c40a842918c0a18fa140c74b07822c0c30284d1210e4ac406983ff0d3221740a88636812f0b3417c809684eb17c4343426b820a4a6a0a5c26714be2ecc184814b04d609d482e8bc1097626245dc80b7050211ec2438bb5068e51149ac8671246619842e0801e8503099c0a58a5f20ba1d845e0427b898a007213ac26b04ce052c52f8bb3061209d45dc95cd13123e7425d87dd178213bc3368fc3169509d61338bb304d62ef413d8275178509ee133814b14be0c2438584a9178212ec8d880ff169509d652f8879029509ae1338a5f176613141848bbf0a5a2f0418087090912052c2b780f512e20e1c5dc426988222992114c10f091208a2133d5eb001509860e68a332739092e16785b68227) (ReplayFast.packedGroup 6 0x4afc2088e29156d00ae02682eb03b6009400584c50612495caa787dd018651bc05b80e300560d8c03480cb0ade0b4c16b402b83b60094015800b0542076c012802b082e01341848d6b04ce042c698402b83b6009410c804d05d6495c3ee8f99098a02248e6868128ba17ac3018d6b03b60094005809d005627943d8801d191d00ae04e81db004a02dc02682eb24ae1f747cc84c501124734340945d0bd60c24005954f0186241c0828fc90332042401586ff080502760ed8025016e013417592570fba3e642628089239a1a04a2e85eb00160c24aa780c30fca201448381050c0635ac133809d13ca3234a1784111c5221ea04ec309288e0aec21c408983b6009405b804d05d6495c3f288051ad60842026c11101120bcc02684bb03b60094005811308f611fc24380ab013a02a46548a9b026e16a438c887d1f3a0a244638c5e826f108c05b8e5907d646fc1a683c325c21a8443e81730fe21c5a097c02b03b6009400588c728fa22ac96b8c63020a1bfca12411181120bcc026826f0e22076c012812f022611fc24380b70296044409b414b83b6009405b800b01560cc40cd80cb051604de10c8ca88227013404482f303b6009408981d0825f076c012800b19a602dc04e81d10b5216cc5c280f785fa3f12044c1db004a022407b812f01920222097c3db198d03de0ed8025082e022609780f703b6009404481db004a02dc0268d6301ea086409b414383b6009405b8d630eae0adc04e87ff243904de26181db004a2a7c6318c771f0a2bcc243866d053e32a2097c0f703b60094133800b025e022444d80b701560c0402289f30bae358c336901f01960a7c2e281f90492424c00f8137092226c41b790e2826f330c5bf8b171952056c208815e825f001c0ed802500161d5c04e804f01130864663404f816e02ac13b820d076648748f08d630a5e06643288441087e066c065804f011102760ed80250912121caa28213195d02267bc8e4d145e399c0448033013a062a07bc04d03b6009400593d501ee31ac05c8a89283a04b463440f788fe01340ed802504ce002c07b80ab016e226c0968aa7154601143368d6301ea032c0fc8a3b053e2a6c208807b20221372096c1db004a02dc005810f126a422c9c386810bd6007408882ca81ef01349ea847f04ce001c0ed8025001608343ab8427243a478414183b306020114328852f033202ac05b856f019610fc220804f1c9a3b745178f79006614641a2404d801601340ed802501920a84664404d809a076c66b812d18da076c01280b701ee12ec0ed87ab155104b60ed804d19ae1c44012800b016e226c9138aa9171223a46a58cdb022232ca026c1db004a013420b8cdc809b01340ed8025016e335c07bc4111c5232ca026c1db004a013405b8cdd18da358c07a922715523e140f484871992084c659404d81ee099c0ed8025001602dc66e8cc91ac602e407a8b89008a04b466d86a9009a072c58e404d809a2e22096c2f103b6335c00583190d8a1224a178757106220cc90e87c30f221db4328812f0d9e093c3b881050d0208b43358b1c81ef076c55481db004a02dc66e8d6301ea07a202cc757076501360d38340803b0c0480f85c5016e358c07d819b0bae27cc055836d1c52100c3a893a5003e08aca54400b809a076c02c8a730986052c00580b714c626ec19a87e5100a03dc064841714d229c4109871b003903de00582191c5229a413492be80b301640268267001603dc53b812d10c22a04064821914f904b6133804d01ee29dc00581db03de20f41c340f780b20c5407b810785e6002c593812d0b5211fc0e840f781ee127c02c83150986013400581db0432041c19a87dd0fbe1f947cc88050e661a0409b80c9082e2b2a09bc7c30f76130c08382eb11a2002c59385a9016e45547f58e2904320c543838ad9158e2ac46b189110b8a4f5423f8b41257e03d4220843d14ae2a4c38a8ad709aa424c0ec83991482007c12385791f21041e0058b270b5202dc714831509862a9c54d8417154610447e740f7801602dc02c804d043238a407b82eb04b211fc2438aac81ef002c10c8aa7153e105c23f83e680b3013413381db150e002c07b8ae10976086402c40f78016013413381db150e244452e81d905e2086456680c908fe2b6c05b8b2701ee2aa46b18e291fd616a424e849f13760cd421e8ab70882107c3ee841122fa3e2207bc04d04ce076c543800b2836016602c8acc809b013408380f7097604da07bc00b0432041c026814b03b602dc714814317f62f5c5f194b9066a121c07b8bf68287052c0648d6b126a2f6c2088bd2826f002c10c83170296262405b8bd71c520bac5f1848704b1041e0ed804d0296041c60684bb098a002c10f8be100b200745fe848704262fa2083c04d03b6052c005941b17c235ac5fe404d809a041c133813709760b0c388831300162c9c096955b043216a48428357184104de083804d04ce12ec16184c5026e002c05b8b27043238a42d48303184104de25d82c3062604b617984bb001602dc59382191c5216a40e888c3090e32a2026c10709760c4c133804d021712ec00581db164e16a408588c304323322085c4bb03b627e4615410784ce04b4083800b016e105c06481430626131409a955b224208645d081230b52281c624841f120e5174aa7813709c2042c1c1414387b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc92b87e30f6e4d74178815b036a27b405e812e893714f488744959d323cbc0938e74891b15d427c44899ea23a740948e06862b26ec0b583150259121e17e93888193032407b868b06c90cbe38387050211080e08294c882e30bb4259832481af04e406b852a817f0cf4197404985ee01240b880bf04050e3e2c6925484970d5c1f381d1081e092c1c7447f84320a0a215c5230df509b62158596836b01ec2b081b484730bdc11c866304d911f623c837f1c4911e6058830d072a0df470e430d87320e5c186434386860a8a122c7590eaa134412240b181623bc41cd83851ef911ce171909a88e33d2c7ad83d51c95118e00b83d088c31a2422ec30b2a99116e2d98f3a88b3005c11541f1821a0ca40f8959a88af13a4a20445583de463c0e5443fa2f21c4a167c28303af0b3c0eb8b02886f162c0e94431802e1d620c2c16b030a0d8a216c1730b62063a215c59120864fda214c63b0c8218143a9442785aa4f7a068c00713f1028606880a088370e3420d442590d20a6c814441f814e05ac6b583ea800f001c9aa408f800e023a046c0070119005e00380168087001c021428f800e0a3a20ec00711f5106e003841c8833001c9a44417800e196220ac0072a1d104e00392488823001c998440f800e4e32203c007272d0ffe0038c8887e3001c5a943eb800e29aa1f3c00718050f6e003841487a3001c69a43c5800e34e21dfc0071a210ece0038d0e8763001c4e94387800e106a1c1c00709190dbe0038bca86db001c63f4365800e31ca1b1c00718c90d5e0038c96869f001c64c434d800e2e6a1a3c00719d10d160038ac48683001c6814335800e3302181c0071a410c060038d1e85e3001c69142d9800e349216bc007155d0b2e0038aba8587001c54842c1800e29fa14fc00715410a2e0038ad08513001c5674283800e32da140c007195509ee0038cca84df001c6664269800e2d8a133c007187109660038c4284ab001c611424f800e3142123c00718a508f60038b728457001c5d44227800e2952110c0071725087e0038b808427001c5d34211800e2cda0fcc00715f107d60038aec83df001c51f41e9800e2c2a0edc007163107460038b428397001c5a241bb800e2cb20d6c007083106460038412831f001c5f6418b800e2fd20b9c00717fd05ae0038bd882bf001c600414b800e34320a1c0071a6504de0038ad2825f001c67a412d800e3342089c00715a904460038d368217001c6894109800e34f2083c0071a7503ee0038baa81ef001c67b40e7800e3382064c00719e502e60038c2e8157001c5c640a9800e313204fc5cf02d502760ef94fb1f89024e358939e8113001c667406f84aa1ca411340598e1a1c3c00f404f8a4206ea026c2d31c7101161f984608057027c073802b03ea0e347bb402b8732567a012c007170251e46114021800e008200ecfe100de3fc2008c2fd085a017c101400b86360cb2003c00b03b6009405b804d03b60094133802b000e11fc243808909120044022805909760c2c027801d236231141098c3080b331241098c32809f002c0ed802504ce00ac044800708fe12242438011008a02dc05583310336032c1458c330f6230c2022c0b7043230b416c8c46803b2d841098b5c8023312c1098c34800f01640088007011200ac133801d15021ec4542401d8112004418580070056099c0ed8025003a027425d94330fba08647ce95cd1891007600e8011000e0224015826716ca1ec45b4401d8022001c0ed8025016e002c055802b04ce0cc43ad889b017603dc0cd80cb233a16a40c78093044a12ec2f58a8527a2306a008c0070056099c0ed8c5d09760324003808903b6002c44d84710151001e0ed8025016e002c055802b04ce1c241808d63082e27cc2eb819b01f6041c0038b2728360f042e2834f0ea229f41d9801f00221d5c11e8a74800f076c01281070016099c0158089003a0bb4a3b800709de1f74a0d8f9d2b9a304a003c4c303b6009405580b71ac6032c0cd80f50602175c20b8007009e065c3ab901f0b8a09244fa89271391007626181db004a02dc6b180f50172001c524801d136e2d6200ec41701722d9452480ab016e358c06583010bae01140ed804f0eae44c480f81f9053e17145718b5d04921584208801d0bd6215a083c00b03b6009405c80890056099c5b58a8709de1f747ce95cd068d0326133802b210a02240ed907f150d024e044802b04ce4b4c4188fa101262a14a078c1a81530224015826703b62a1c13d8c5c813b02241768258811300ac13381db004a02740158267011230a425d81db1856130c01280b70016136441788311f3a3e647d080a916b642140d681d1184a16a40649359184246fc53b8423051204ba054c89b050229da044c02b04ce076c0128089013b11fc2438c2104263072044c2670056076c012841714ee002c05c8711185602240968219184102260ed8025082e001c3ab804f028500ae015805983b6009400580b7009b0a8471481888057076c0128219009a0224a6b87e5100a0c2c0ed802500b202dc01581071c522b645658191156902260ed80250432076c01280b700560224026405983b6009410c81db004a002c05b804d00560bacae9808929ae51743ee85eb1f324734340801d816e358c07d89f30156076c3a8801d00b102260ed802515b62b3419487e5100a) (ReplayFast.packedGroup 6 0xce61cb80aa86571204055431d870a02aa186c38101550c061bf80aa85f70df405542f586f602aa173c37501550b5e1cd80aa85a30e6405542bf872a02aa12bc5630155024e049825680030dfc000428986360d0a143c92b06550a06016841a84f7021421b4279802e561a02dc05b0935013e2a5804e8127133c0494263862e10e212bc2c505f505fe09a817e82bb05340ae4009834e0022125c3890155063e0c780a6817b02f40e8421da26a09e415182d5142904be3ab87530c3604ba107c26308a2113c74b41f19d16098c2298f1a83871874125861d0c42188c79b41b781ee0fec31f4083810601fc00d41a39d4e068c093812b1bd106ce2ab854b01ed068e73d8e6902523792015c02b077602aa0cfc40d015505c61eb937c8283047c20c8e908087047c20c8e9280030644021880900024a52097c711015101ee03d80aa81630ee405880aa8237095419a830d025904462388e4507a6391a07bc3b5038602aa073c4c70d12120c8f840c9a8a2089a055c0ab050102e62e185f90c7902ae00b812f05de0b5c08880ab019203dc9e28423019203dc05586b5099e40c400b87590922003423740ab86ca0c1406480f7002e04bc17782d7276a0434301935d0fba1f7c24c83471f3a3e840a094c7018616a459380e71372477c00580ab0c0a484405a8207085202e420140c9802e04bc17782d7019204469ae834681930b5c2658017025e0c2c177832528ba1f743ef85eb1f3a012c7d09291018638cc07384bd02e226e4a6380ab001616a405a82070c7602e61b380e280e7131c2304019822243f480694d50031017618581708033046c14a80731fe2044487e900d003202c401593a508d6423c7f6805d0ada0f8c93c405d80ba370c6e583971ab9006608d829500e6068c00c8183020a0b5c07b8365033e1054a3e80c90f3a0acc3e691f90171067e16b80f706ca132c994902e823743f42ab855505a1044614a8073037a50ec88c90fd224a3aba00cd0fd052a01cc26781110126244c00c4111899e01cc0cf80f1023500660d9829500e643f4847811b0e160c7400c84cf0126068c0db86bd05f204420d9d0fd052a0adc267870b00e63fbc08d80f1033e0c7488d8787043a21dc07140358a5200d421a83c306a1063e1f5817302be35ac48c818a82e70fac121816b083e062c0ab84bd0432063a0a1c42d07cd0446334825681fb0bbc17a821e8153005c054409181220b9a054c13701fa002c00b808906ae02a408881730366192c11582ed26ba050a0d9c305002e074490882f125821e747ce87cd0fba0434182801703660c841f382bf0b6d05ce088801706ae022408493c11f3a1f740868305002e0c949ed938705da0bc42f5822b27ea27c2088c01706ae0f140889285021104467f18017078a02241ab83e702221f7458d8af5045504460868305002e3e743e495cd02820bc406190870c0a1a049c58403050e04bc2368465042a122c75440a9802e022412782eb06ae08bc086830500160444a8d890701521f74251820f07cd050e90882f08223005c044824f05d60d5ca3b810881fb002c00b808906ae03f41e2874b0212132c59840fd802e0d5c044800b0d8a1d4c05483e7022208ac176935d03e224cc178824f018618149c592e50806488409783c91fc2122c17c852b027e3b9419b846701f9044600b808906ae1b143a980a907ce0434182811126ba180c19282f109461f741078605014608bc910824f0a560cc2088c01705d62bd412740a9802e02a417582ed049e135c22c40a9821a0c143018325097e1f7400987c90d024cbc0f3400b8512050c054827b05d6002c4f294770221050e00b814302e602a413d82eb259a4d74180414384f60a24054800b03e22792054c0a915ea0a24231827b05de005c00589e5276a180c3ef84992bd63e8420994c68017050c054827b0512005c0058d6b10aa0c020a1c33925e2050a19cc0170671002e005814b8eaa3c22005c4630016005c3aa828906c2052c0a1436184f6002c231828905de0444265845d0d024d744538300801709ec00b828906c20a6400582af0152229c6b5830086c30a24231801705de4d74180903116521d6219cc3d10d8a1d64144814b84f60bbc9ae925706021f743ef90311f42044419c80a90cae055c81d84bd0b522c9c0a543399f3a51f40828103262a03849f8430da7aa0d8a135c1c90b2d02c60588479061a11f470d424b9e62187c799411d933e08fc08e41b585824e1c12341b393ee4aa4178868126ba0afc17691ab0456226c1ab40bd811202f4178813706120f6496040bd836601ec0978079011204dc1e881b507ce1b9420380bd0496038c04a80b50456104c4ea424b87a206d41f381b300f604bc06180d3019e037412585fd049d092e04481370dca0424184951b03e21f741ab8f9d0e861ad41358140836704dc04483d1036a0f9c372810910aa04dc19487e30f6e1f743e487bf07ce069c1ab840f033a24cc08681b30186092c3108420836b022409b92cd02121d54265832916621f741ab8ff5036a091620985e51e7506d6044822b05da0f4409b92570fc61edc3ee87bf1f324d7417884cd0612069c1e081b5049e0ce4097807b0ac206cc12280d5259a10149fc8108848b0f4404483e7081e1b94122903102110ce61e093e3067217a42f5836107cd06d6044822b05da)) (q (ReplayFast.packedGroup 6 0x380c19c8f28801f053429e805b0b361eb43da84e71c5900060008eb9005e37ac01980150d8a00bc6f580011d7204ac0948e6b1cfe3ac40168eb5001e3b0c36586c921963aec76087fd201a09943da8ead0de20aec13b81a72171003e016802f1bd6000475c812b1cd600540078ebb00ca0eda007c019005a3ad400a802900023ae40178deb025239fc758900d1d5a150c1ad87fd0f6a0a640958e6b0d8a3b1415c8eb7034e162c0c3820d20ca3afc870805b1c62003c729402d80023ae40178deb025239fc0958e6b01d63ac40168ec308da0a64090402d805e37ac0008eb9003204ac7358eb1027238c401380150d8a1b2c3648ebb1d820e7c1328eb31d6e0aec1ea81a7067e413c03e4019805e37ac000805300aa39fc75680191d6100560178deb002a39fc00081291d7100560008eb9005e37ac00a8eb31d6e04ac73581391c620f540178deb00023ae400a8eb301563adc016837b04ce202200ac02f1bd6000475c8033002a3aec1cf8eb500023ac400c8ead0a8600dc0178deb00ae0d6201bc0011d723ac401b8ec305321fe4410911d06cd00de0008eb9005e37ac865844f00e100ce19c8eb6802b00542ad802f000200aa00ac02f1bd6000475c8015088204ac73540159d82142c75880151d6a01d40178deb00023ae416b855b00323ab46f780550a6e4f3c423884d1f4e2084885812b04ee39ac7ff844d06cd00560178deb00023ae416b855b00ae14d40958e6b1d6200cc00a93ce806747cc6f7402f80023ae4017804100660eb41d08ebb1d6a14d4758805100c200dc73f406180a200bc01983a11d6a0eb475d853500823adc00080611d7101460288eb1005e00cc1d68ebb00023ae436686cb1d823b0c22082991cd6049c73f4051805e00cc1d08eb5075a3aec29a804100023ae402887f910420d9c0178eb10d8a021415c40658d9a0192030c07100c101962208ec0806f0064756806300e20d6a019ceb7005e000475c8eb3006e00cc1d38ebb1d8a143436686cb1d623b04761820b224a39fc7568537024e39ac13280651d7a0f4c31180e5034e0df40c8884a81cb000475c8037005e00cc1d38ebb0d9a3b043658ec31d62082c73f81271cd61b1488040339d6a00cc29f85431d863ab48928eb080673ad40708eb31d6e38c41ea8033005e09ac02840718ff220841b3405180820d54017403781ca3acc0208eb7005e000475c803307aa00dc1b34041889a0af201bc81f067d00be0008eb9005e3ad417d8eb6805f3adc0008eb913da092c15f8eb3254a3aea014c00109063ae200ac7f3108d00060148eb3002a000475a83a51bd600b401b8ebb0a1a00bc0208848805f014401780011d6a00dc75d80291d66143475b801507f6427475f853106f9014601780291d6600540008eb5074a37ac01680371d76143475b8e5322760142020cfdb252500be00a80011d6a0e946f58029006e3aec4f681a71bde06cc75891591cfe00bc071813900e100be874829720520c6475b84e304364274005863f0c761bdc38f832d0ea500060148eb31d6e00dc1a980f7008200bc1c88215006e3aec1ea825109c642740004251806e3aec74387eb207a14d400a8ead00c60d6210ac08500290106247801480533ac41fe8015075637ac1ce8eb51d6e00dc21e843b1cd63b0401481251cfe01046f58ebb0a6a069c9304041802a00dc75d90d505723b0c14a86c71bde107200ac0371d7600546f582d11d6d005675880371d7627b475b834306023acc75a843b00820fd4154806b1d82021c7568ec30d8e190c0d3801506e200bc27483f9085e0d4200ac0371d7614dc22684671cfe005413f886e806f094410a8deb075e00dc75a82811d660b9c75b4281842a37ac1d7849713da21d210ac2151d6d09ae3fa82679fb60cfa10ac2151d8a1bcc1104215806e3ad418683a91d66186c186805705020dd475e88070c5e40f475f853b06b100de2a48433074627b41c680371ca6099c8a992a500d6117c1358327042a13da135c26704a20e8c1358eb084cf3adc2198e7f0746099a01bceb7086639fc1d1803704cd01c60928e6a806f0e8c44e89ed254627b49528eb3071a3b0c1d183fb1d7e14e40388eb704a215241c990990b2a43cc76085070a3639ac3218ebd006e166c1e983b106950e4e4f692a51d660e347618eb7086639fc0e481c11a9a0a9c1b683d50723036c71842159d7e3b0c73f80c31c660e440e481c11a9a0a9c7568225042a0dba1c8c0c31d6e37ac1a38eb3125a41421c6c251074642ba193c6331d89099e6f58347024a3acc21e8e6a84a31bcc7624221802e1d647624067807a088403383090595019e05a82ef064e1f7c3e193150662099c07a8fad0cae53bc128403d802e0efa008c03d01d6019c00841bd837a06fc058413186c204c21c5c4c70689095e00b813707ce0c1c17683c528661f743f18f9d1f321edc9ae82f1278a04243b3929123f601ec12b930e87130b2c113892107d50e1e1378335233e04b21c2c0fd001616cc10f834d26ba089a1c1c1db04224d740f743818a3e39b20c8c80b03210dce16e94b3009901f61b9807c86ff0dcc2b2437d86e615a21bdc37307b50dd61b98386867f0dcc19f436786e60e0a1adc37306b50d661b9835886ab0dcc1aa419186e60642055c39101550d961c980aa86c3122c0554347871a02aa1a1c38b0155) (q (ReplayFast.packedGroup 6 0x22349f48631066203d48ab844308f6444409987950039003600b80e90eaa003405a808301aa1d6c0f392790a9e06e2041c0e9002e1d54097800d01760424325811b05de16240be831f0106033c04f85890dee037c09040cf810a03dc01586f7144502eeaad83ed0175027e06f802a810702d404f955b014616242a780e3017601fc041832505be1f747cc80cf0dd61b7c11f84771dae236a067c0a3016a038c041955b0a9e02ec0e6801d03f603b4198401d8c7604442f582cb23f6042a006c01701d21d54097858902b6003413c82f901ae0c7c00e863b0c0217ec33984ae803b05b400b863103ee264c02c801d0bce09ec0e983c70b4201fc11b80cf126d035e17c8589002e0354304912f01b23b5c93680d7053a04fc24282db262e0cda006c15b01d204bc00b87550212046c02e822702260b0c165838906ee05a4006834480bb04240bb834f047a01741b6415b802e03a43aa812f0b122c9c05b86311fd657ac83b815b02de059c37b8ae503aa3f84893416f854206220b3c2190832047c079415b810a056c1c792790dee3f840de40e981d20864075c419069103a60be810901d6059c0b7819f047a0db410d84bd25b246c41b780e90015067e0b7816701d604240bb822705960e2425e80e9164a002a0bbc10901fa51dc0cf80fa82df04240b380fd06c60a0c0b7820f001505be0848167043e0a7c09a8363021a04b407e80eb002e0cbc0748589281605ac31f896124da07642f5847702de09540bb87370d020cd4248820c82cf06d4075801702360acc0b382f7047202fc05a875b2746264c505420f833e47d208dc29f025a0d8c12a811b132a31da0dac10905de06d4165836d28ee042a0dac10905de03ac0be84bd020e03a42c4940b0c7e25842d485eb041e084c0da84fd069d06d6084810d118606d2109c8c30581083e15989cc820f12f41e7800a81d703ac0f58213020e0114107800a81d705f408480fd01d60c8c3ef8fa1043603eca3b822723be0b2a07dc0fb23be042a10dc23d23be0db2083c17d021207ac02284bd0426041c089828b05861a2c08482ef064a067c3ee87191f3216a46a48730820f042410982ef002e05f419287dd0fbe1f847cc8fa10f221c649d985a90ca218f421485eb0b1647ec1a78107005e04341b085ac84270d8c137812d250a0a7a107c17d10860422075c10906c609bc096829f05060c4410f401981d63ff400c83790672560a084c017011204dc084820f049e00e4109947706ad084e1098017041e093c01c8109026e132c0448417043609043a988a32a3651741f387dd0bd6012c25a863f084600f478490f9037e22ca120c9190437005c1078215849e022401c80c48427005c10781090016005c1278039026e132c04488d1018e239405e420f802e042409b84cb0112083c109800b017a4d9443184590b4e0f9a109c017041e09c400b8089041e042409b92f1078a507417888a315ea005c22c82571e120ab40e8420f802e042400b8357026e132c5988088841b1624215940a841740a4129840283ff105c1848307060a0fac8ee82c283f33ca41258f1283e31d541224015802a3cba0f1c1c305d2163a0e1c597001e216a0d9c309019a05120cfc8890fce21f47ce93b5025a4f0414f4195a62a0ada0c8c1ff15ea4b720c3c1e3049244d20bec415082e0a7a05dc0b50176027c1a840a7821a0a7a014c3e70052029a0b9c151032a09820b8c2f91bd9057e05c8099813227c20aec007058a104200ccdef1be61be400c8dfa80c7083c0f8403985d60bcc0444009802e00040048241007100f63a9917a807306ec0fa81d1124207e2019c63b0386002a007c033001e00f47af40338b0615fc218402d80c60d72007c1c9007a147c2c28f0d005a3c7c6fc8d9b02e210cc74681251ce60fdc01e851f039216140168f1f1e1a05c42c181a70a42000428e8f270a0e146c0df8ee31b3605740198e631e4600e42248f25044a003c0af8bee82e337e417a8f1482bf160c2bf851b007a005c1e6817102be104a0b8c0170eb23e320afc0b5146900f62bf800b0a3e146c72c803d0e2216140cf851b0afe160c022875908b500f62c2819f007a057628f851b1cb1056e0429488829b1abcab94121829a04841a383431c1905367a28e0906ca3d62090ce0505a23d22048c091096d00e675b924500723842088c47102e20442079ce911d1a0afc74740eb805a3c3c78f83471bf503960728af5069903960f580e503162484af5834081cb08d418c80d5137a079c304923f032e3b5c29585fd066e03cc4ed40c7831e0f9a062c13726ba0bc2055c2271abe0d3203acd5f04b101c6032813700cf0f9ca9e82f080cb24ac17f406185620fba02dc11f1d41015e1b086d280a7056c0044051818e03140ae8b0e808f086408540458506019c1d9404182b6000201bd51b06420bbc1274033808a2272017c107048e195c084402982e6057a00cc02900320004016802f067237fc01980150a3e152437a85950702069c70081611bc2011c48b4033802a1bd4047402f8032152401795c325a900be000802900320d84017817d040e005437a8212805f00b428f86d9008e09f2014c01906c2146c36c802906560c0c01683e501c60fcc741402d805a0ce41258df4805b37e40558f0c80531bd400a4019803237e418e8f1480330bec19c8df6802b) (ReplayFast.packedGroup 6 0x5cc0ec828323be21f47ce87cf029208cc1188050809306343168260806b2464009402f8026502c3a5800d1232004ca05874b0b1200cc2f58019005a0034084801d068a131c009940b0e9600b42c480330bd60424177945c803b47ec44a88970f421f9c00981ff2b9a546c072825880330a7c09682010669004e01a861b003a02a4017829f04de0d8c00c801315ea57ac98a821f050602542dd91df097a21f444188851f3a1e44401902f25f6128419a83df07ba01b41a38130802700d400e802f0c3602a412a8013097a0b3a009c02f003a00d41b1822f002e00e400c829f061e04d4137861b01521c143f491af10fa03d43e487cf06620454142821f066a1a040ec84cf002605aa01ac01d0019009610c82ca803b009401a802f002e02241378753043e0074438887d23be0a0c05b95eb04aa195c81d85a90c824d642ad8056803b00bc14f8025025a132c18b80170ea609bc0448f9d1f320e1c8fd85eb0c7a18fc2d4855b252205140618105003a0954024847b28d20d8200ec02f053e00940968f9d2522030c7cc91fb0bd60c5c1c380170ea618fc00e85988093195c8bc903a804b00d401780170112087c137802502d6012c12a86570c0a0a7c00b8089063628c419a953d0f363e848f18283016e03e402487448097087c00b80892bd60be498a810302e20a0c7638ec903fa12f42dd84eb146200cc47383350ab61944241843e804b0c6c3038023004a095411a9569262a488c11280af13b6065c0d8801a804b005c14383350c0e087c0448657004a478c14180b701f2004c024c14720750096121829f021e132400b808901fa21f44418f9d0f8a051474082c7018609349118024806b00d40178017053e09bc3168af500520cc418980f52a664f1419a403595ea00bc00b8089053e09bc0968255062e132c32b80e7066a556c05182832a1621f47ce804b028a0dac082814e805f00bc0168035002e186c054805d08b20bb4024405d8c3602a400b8af5049e00e4024c855018900d6017802d05de00d40eb8047097a012405591c700ba4d74181815715ea096202ec2ef000e0c943ef8fa105161fa457a82c08093477c0d78888808f0b2c9ae8340807f3f9c0cd8330806b00d401793c5005900d6017802d0c0a0bbc017802d02ba0c943ef8fa10fba3e7421184cf006a004c01f80a5015e02dc05a821b071240bc24c8163298e19442d4803300da48848ad88da807f00bc016815d006a514c16984cf002600fc17783250fbe3e843ee87c908461c2c30d8017262a04fc15b802902023bec7838e3d277e011c2d48635207e3bfc93286c71dee0f841d940479c7a3bec78180331e020134906800128a203240b08269047a04344bc4035805e00b401f873b0d56108c267870b006a040c8b1813b012248840654035805e00b4267870b084612dc35886ab006a39c415b82b9032a57ac0578047088e55f441c9302808f11940234035805e00b401f84230e16005c01a9315032a0a4c77d807708d211947448ef9024a0b9c1808df31dee21d477f4035805e00b419884cf0e16108c25b86b10d56057417780af016e012422384450ca220e401a91bd00ba024c24c8127120e0e2202ecefd056e037433e8484809311a423280471d120384a734047856e55a4166403f9e1240c40ca80e10272380c73a812b27de181479790d70e7900be00b872d02121d4c017863f0c8217ac2d4803d85de0c2c192945d0fbe12649b4402f805e1cb408482ef002e1d4c006830b064a1f743ef8f9d1f323e8401e929123f6030c2f5863d080616a428d9153207e1c640718651097a04f409c80b7016a239c147403d8e5a0424177828b00e60d12017c72d02120bbc00b87530616186c6d48f29002a007419187dd1f3200bc01e8f1d06d2431c2ca81f90a363cbc4d3863c807b36a4173830d1e2621d4701402f889a0d7c1ba8f1d100e40f41aa853b0a7e1cc200ec00d0c3205342464015821200b41778417002e00743a9803d1e520c8c78487dd0fbe3e647d0802f0392162c2ba8e03002a0c341a38f1d1e262c4c21e93f0805f005c214863f0b5217aca0894c6803b00bc2668109005a0034354803f05621624354841706521f743ef8f991f42007432884910e010076575903f093216a400e403f85de07bc2658203120d00be0068017034e246401e402d82260424177841726ba0b640168107008d00b6084811304be1f7c7d082ef26ba0b640068109002e00b410c810b123212f401793b2805b042404b8af501f5007639a85eb006500660538362801b0034016861b003a04bc024803f0b46186c024899d276e423c452909b0432006403d91111be501263628419023e3a2474686f50dee1bac36f814101e63a5474b850b0a660dd4406837e803b0034016899d276e007401f810901d63c2477682b5030a025c02e8388805b007400680170eaa07c478495eb0569007600b803f003a1d54006817d02123c2400b82b5005a03543ba8725018244a435f402d816a028c0f5801701d6390c226819d1dda061408380030efa40f40168f1d06be0dacaf5807b0a5601240438e02807f003401f401d801a007457a82b51e1100761f680b50146007494180cb066100fe08481ef03d2076c58081ca803b037c05a800d003a081c318840300d643cc198401d801a01e4aad80b5007e3ff4043806b0806)))) (q (q (ReplayFast.packedGroup 6 0xc00a81c90056008c2c6802f21ca0a9c8a986e11e3a3cbc17d8f28805f008c0178009002e0864122402f8056008c0018009002e4b8c8a2823b01e200bc169856f048900be0018015039200ac15186d70dc2111a00dc6a3063624ac00d82a68057008c001801503920034495841900b5008e001801503921b6c01186f30012005c3aa892b22a6047c6a8806307fd008e0048017054e1d5418d892b00370a8c00cc23b228900560018015164e02dc00480170a36115c2f085930b3e0eb41f440158012005c20985e51e761bd478040038012005c00880030046005400c91691d0a24049b381f0803300ac0048023002a005c05e80030022002c00c801b03ea07bc0ed8f3b14261bd436d91b8805700240118015002e146c2f284570bc202dc1e18b1e802b008c0018011016a28d400a8901269e1bd437981872a8e21943f74015804600240158017017a0044005875500422c9c79d85b1002a042c14186e5059500862ad85a904e600bc57a8020805f0024005816b053e09d4096402b91360042011c0110006003c1588009002e02cc0a540218212002400b87550016063c205802c8007002421880170006091405b8219001210c47218f09002e008400781c50442008c0f68f3b08ae17842c783c32065008e00b822b0156087a010c0090862005c05e8013070a3cea001caf5016a0bf40f580090862004413b80171dda380c7848e4300aa0aec01381a7038a08844b383cd00061df43c18fa70f52139488540118012008421880eb00420024218800d002e00441228f092bd60ada008c70b05fa02d451a803b0fde082407f8011038a3c22010c00d1256047c20c80eb0dea3a2200fcb270825007600486f50861006e00b81d10012002c2d885b3037650f40fa4019a8061bd40d440158012005c0a140138012005ca2140118012005c5088e5e801300540088009004600bc00980dd05fa22f4006955b01a6006400d801d05c20b7400f86f70dd61b7c058802b20520fec1558033023a09742ac836905c6402a00fc013005e008c004801501ba0bf445e800d0032006c008801f205203dc058843d027d007e00e8013005e008c004801501ba0bf445e800d0032006c0618011226a49cc3408454803b00bc004801501ba0bf410481910fdd006e45e85870af61bd431a86a50416061c10440198012004c45e800d039e02fa00ac01108120022008c0090026008405f8011003200240098021003601e405a801d0b52005414f812d066a043c1f6808d12e500560178009002a060400880130042006c084802305de011c25e80d0803b005400482c9006500662f580110046004c004802100360c54084801f003200b417783230fba3e6400e838b0e69004600f8009004600bc00986a9002218c401a80310dee0104024811912dd012600f80130d52002402482e105ba078415581171362017c72a4049803e004c35480090412081406d808b2325010617e800880630a9c89a8119022e017c104804d006100d6034886a802300bc00a8023003e004c3548009006a0104034925d0066529417e80b50fde0dcc21381e1054a26c400884868083007c00986a90042002401782a70232045c02f804104ba00cc026821c8083007c00986a90ae2523201ac0090026008437a86f70066088c12e4021806a007e0048013117a003200dc74b067a057a00ac00900260054006874b01720cf41469573013100560048013055e07cc00a8021010201040048013055e08d49bc80a30036007c23b86730d3a08fa00fc0130b0e0024157823526f20bdc01985c304920a9c2ac907126de007a020c0210102008c01781a110d6037c9fb4021802a002400982af03e608d49bc8009005e004c239808700d20a9c353869d0d2100560048013055e07cc0178015010e426c03490e4802b004c9fa8009055e08d49bc849304461a42004c00900260054978800c802b0024017802300261d2c49581ab01d500260178013009200243a5892b0082005483b81791c6a0b948b481b6802b005c09180208013042407e8049005e010400a800900430004010935d0079002601780410046004c0ac907702f238d41729169001206dc37b802a80830124011802f0026087c12a804100a641dc0bd8e3522d252ec0154049805e005c0e881db01fa012c00a80488097004c017801703a203f44958049805e0e0a01ec34d00820962018c2d504520ccc151402380460a6c00940238026008c1de8188804700bc4ce802303ce066400991dd021216a401881ff005a0bbc0e781511f7a531c25e8263059500c600991dd025a0a7c01181e7033204240e7825d02a2087c1e582828047008c31780130dde1bd437c858703ce0a540cc802f039e03bc21281510896457c0d187d906720bec70f4023a25603540f381990026073c18c863100461bac37b819700de1494065844a805f00c40258109002600b401785a903fe0bbc19287df1f4240fca63849908ba00f429c84bd00920ac42c481a70d8a186c77d8eff0a16159c425880b0359012e0098061009100c6018804980261624006874b052100d60e780128063004c0188235056250aa018c013053e0ac40178589006a0cd408781cf02ea04b400c804902d6012c05185cf0b860cc4018807f0195012e2f985f5053e0c5c00b808904aa0bcc09a870500260ac40178589043e) (q (ReplayFast.packedGroup 5 0x50474486f70dd61b7c74a8e970a1614cc00080f3000602d471781a703d602149e78de71092213c013877f0ef6026c002807c8023003c08f8419056a3a22007caf50007002400185a9002e007a001c011001e000c06a8009002e005422b84ed003200348aa83190675006605b8010802b2c9c008c00f002e00242f287551e75003e00180010012005c30b81a50bca00ca001c00f0012005c001400f802a00440b5800f02a6004414f8009001624ac26881d9062604d400b80890b6603f438285e50506010c8fa831b0d46100443e85eb0f7e1f3c8f48217045a076c0c194fc802b087c008c009002e0044001c43100060912008c011000e003c4958015003a006420c801b0012284c005401d802e04dc06680668033003c49580150022001c00c801b87d60764004800b0b6650cc4ea87df012a243498a82c08033002400585b3125613bc50987dd0fbe041408787bb1f4227bc0c5903f02fe096200ac011000e005c115822707e20d344b592c08023003c00b80092596002400580170022005420c8019142606cc26482f08033002400a8011001e002c00b81370b66010c0d285e4802b003c0048017259900460078009002e08ac11380fd26ba4b341a6400f8012005c3aa82450012005c3aa8003816e00040048f350016005c5938feb1e5241b43108f3c800300440008003001e06fc784400f8002000c0048193038206fc00b84310de61d542c6806510d2551c83884891be60c7477e400180120004007801388623c22007c0011e120024ab8800f002e42443aa400f8002000c2a5800903424d846f98e891e1210c437981291df90006001854b003a45640078001055e1b8c37c90e908ea03aa000c00f04860024001801d002e02f42a5804f0b22397c28f80090016000479d8f130b6216cc0b2400f8006152c8ac801d05761be4009800f0342380c74c81291e5d004e15d86f900060ad414b854b22b200748b48e991e5e07940948023092a380c44090e2801f003c001854b00124a04392400f856a000c0ef82bb0a96160402c82fd04b5000e0088015001e004c00180e1146a037c17e89ad0042081c10481dd055e061a00ac00f0006006c00e934e801f004c00180e1146a037c007800904d9003e001800f002600240e3801701c20bf40aa8966801f005400181c70392003c009800d030e1fba00ac003038e02140e480130012070c00a800d226a1fba00ac00f0012000c042858f0a8a13cc0e4802b092e023c017801500320a22017c419023e3a3a015c0090862268a011c03d04210056004800f039202140f14013802a00242188003002a002400b82451e122c9c0e48012802b) (ReplayFast.packedGroup 3 0x44495800f002e0852000c00300020044495800900260a7c177889b000e0012009c003002224ac004800b002e004c01c801500320cd4a9e879b1f4247d40aa828280330c4c00b80030022004c01c892b001200160838004802b000c00080b505fa0c6c0078009002e006400a818e8033000c00080b505fa0c6c004801702d6005601f80a10139004e008892b001e01d412a40118002002400b8065000602d417e800f03d6002c44d813f005203d40088007006e1f743ef8f9d1f4201c44dc815500890046137829f2a620cd2000c00f0012000415b8012800324ac0008010800b05540234001823e1064362800101d6))) (q (ReplayFast.packedGroup 2 0x132c01240078002003444d8002800b000400780030012002c00280ad000e0034016810905de234444d818e800f001400080030012002c0038335025a043c360889b02d5001e000800c800b00040078113068a0b049ea84c705860a7c00b8137001e0b0417980010226000c004800b1136234406340018002) (q (ReplayFast.packedGroup 1 0x226c0008007025a0424004829f001e095417984cb000a002c0b5952f08fd001e0008009001a0424002800f0016005c20b802d05de001c06388d11086) (ReplayFast.packedGroup 0 0x800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34780 : (runProg 6 (evenMask 217) (s34780,get4 s34780 0) p34780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h64 h72 h76 h78 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,Z4681,Z1140,Z1140⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5578 u112 112),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z6825 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z174 72),Z3875,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1381 u28 28),(R Z5243 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2251 12),Z5676,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,(R Z7309 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4280,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5350,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2518 113),Z5788,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3102,(R (R (R Z7638 u24 24) u28 28) u88 88),Z3102,Z3102⟩⟩,⟨⟨Z934,(R Z4516 u96 96),Z934,Z934⟩,⟨Z1825,(R (R Z5459 u96 96) u112 112),Z1825,Z1825⟩,⟨Z2668,Z6288,Z2668,Z2668⟩,⟨Z3375,Z7776,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R Z4706 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2107 u42 42),(R Z5602 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2846,(R Z6856 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4195 u79 79),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1407,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z5705,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3031,(R (R Z7352 u28 28) u64 64),Z3031,Z3031⟩⟩,⟨⟨(R Z562 u76 76),(R Z4350 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5376,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2552 113),(R Z5854 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3202,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z985,(R Z4546 u96 96),Z985,Z985⟩,⟨Z1848,Z5497,Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R Z5204 u79 79),Z1304,Z1304⟩,⟨(R u106 Z2182 106),Z5624,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6979 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4218 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1470 29),(R Z5283 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3050,(R (R Z7509 u24 24) u88 88),Z3050,Z3050⟩⟩,⟨⟨(R Z745 u16 16),(R Z4404 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1735,(R Z5409 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z5870,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3260,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z1025,Z4579,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5519,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,(R Z6604 u104 104),Z2763,Z2763⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1347,(R Z5223 u79 79),Z1347,Z1347⟩,⟨Z2220,(R Z5654 u96 96),Z2220,Z2220⟩,⟨(R u106 Z2975 106),(R (R (R Z7107 u24 24) u28 28) u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4246 u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1493 93),(R Z5312 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z5756 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3086,(R (R (R Z7567 u24 24) u28 28) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z906,Z4475,Z906,Z906⟩,⟨(R u103 Z1797 103),Z5437,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2647,(R Z6028 u64 64),Z2647,Z2647⟩,⟨Z3320,(R (R Z7717 u28 28) u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1076 93),Z4610,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z5541 u96 96),Z1956,Z1956⟩,⟨Z2782,(R (R Z6719 u24 24) u88 88),Z2782,Z2782⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),Z4686,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2029 103),Z5584,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),(R (R Z6831 u28 28) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1385 u28 28),(R (R Z5247 u79 79) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2261 12),(R Z5693 u112 112),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3005,(R (R (R Z7332 u24 24) u28 28) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z516 12),(R Z4296 u112 112),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1556 29),Z5357,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z5805,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,(R Z4520 u96 96),Z960,Z960⟩,⟨Z1829,(R Z5463 u96 96),Z1829,Z1829⟩,⟨Z2672,Z6396,Z2672,Z2672⟩,⟨Z3385,(R Z7800 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),Z4720,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5606 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6887,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4201 u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1411,(R (R Z5267 u79 79) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z5711 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3035,Z7379,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z574 12),Z4362,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5381,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z5858,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3208 u110 110),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z992,(R Z4551 u96 96),Z992,Z992⟩,⟨Z1858,(R Z5501 u112 112),Z1858,Z1858⟩,⟨Z2734,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2734,Z2734⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R Z5209 u79 79),Z1327,Z1327⟩,⟨(R (R u106 Z2187 106) u110 110),Z5641,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u113 Z2921 113),(R Z6985 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4231 u79 79),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),(R Z5300 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z5742 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3055,(R Z7513 u28 28),Z3055,Z3055⟩⟩,⟨⟨Z750,Z4435,Z750,Z750⟩,⟨Z1751,Z5417,Z1751,Z1751⟩,⟨(R u113 Z2604 113),Z5938,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3292,(R Z7691 u28 28),Z3292,Z3292⟩⟩,⟨⟨Z1035,Z4588,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5526,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,(R (R Z6628 u64 64) u104 104),Z2770,Z2770⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R Z5229 u79 79),Z1353,Z1353⟩,⟨Z2225,(R Z5660 u96 96),Z2225,Z2225⟩,⟨(R u106 Z2982 106),(R Z7180 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4251 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z5774 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3090,(R (R Z7573 u24 24) u88 88),Z3090,Z3090⟩⟩,⟨⟨Z921,Z4491,Z921,Z921⟩,⟨(R u103 Z1808 103),Z5441,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,Z6080,Z2651,Z2651⟩,⟨Z3327,(R Z7733 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z1091,Z4614,Z1091,Z1091⟩,⟨(R (R Z1972 u104 104) u110 110),Z5550,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2786,(R Z6771 u104 104),Z2786,Z2786⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R Z4695 u112 112),Z1161,Z1161⟩,⟨Z2047,Z5589,Z2047,Z2047⟩,⟨(R u103 Z2830 103),(R Z6840 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R (R Z5253 u79 79) u112 112),Z1392,Z1392⟩,⟨(R u106 Z2271 106),Z5697,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3012,(R (R Z7337 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z521 12),Z4310,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1566 29),Z5362,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R Z5809 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3158,(R (R Z7646 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z969,(R (R Z4533 u96 96) u112 112),Z969,Z969⟩,⟨Z1833,Z5475,Z1833,Z1833⟩,⟨Z2676,Z6432,Z2676,Z2676⟩,⟨Z3434,Z7820,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1260 29),Z4727,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2165 106),Z5613,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2868,(R (R Z6947 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u72 Z285 72),(R Z4207 u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1448,(R Z5273 u79 79),Z1448,Z1448⟩,⟨(R u109 Z2322 109),(R Z5715 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,(R (R (R Z7501 u24 24) u28 28) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4378 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5387,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z5862,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3233 u64 64),(R (R Z7673 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4567,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1865 u104 104),Z5508,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,(R Z6540 u104 104),Z2748,Z2748⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1333 u28 28),(R Z5213 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2198,(R Z5645 u112 112),Z2198,Z2198⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4235 u79 79) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1483 29),(R (R Z5304 u79 79) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5746 u96 96) u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7524,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4450 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z5425,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z5956,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3312 u96 96),(R Z7698 u28 28),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1039,Z4600,Z1039,Z1039⟩,⟨Z1928,Z5531,Z1928,Z1928⟩,⟨Z2774,Z6660,Z2774,Z2774⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R Z5233 u79 79),Z1357,Z1357⟩,⟨Z2237,Z5666,Z2237,Z2237⟩,⟨(R u106 Z2986 106),(R (R (R Z7227 u24 24) u28 28) u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),Z5324,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z5778,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3094,Z7612,Z3094,Z3094⟩⟩,⟨⟨Z926,(R Z4496 u112 112),Z926,Z926⟩,⟨Z1815,Z5448,Z1815,Z1815⟩,⟨Z2659,(R (R Z6124 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3339,(R Z7741 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z1117 u24 24),Z4619,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2015 103),Z5557,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z6811,Z2796,Z2796⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),(R Z4700 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5595,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2835,(R Z6848 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z266,(R Z3931 u96 96),Z266,Z266⟩,⟨Z1396,(R Z5257 u79 79),Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R Z5701 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3026,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z558,(R Z4326 u96 96),Z558,Z558⟩,⟨(R u93 Z1590 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z5814,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3182 u64 64),(R (R Z7654 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,(R Z4540 u96 96),Z980,Z980⟩,⟨Z1837,Z5480,Z1837,Z1837⟩,⟨Z2680,(R (R Z6460 u24 24) u88 88),Z2680,Z2680⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R Z5193 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2172 106),(R Z5620 u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2888 u88 88),Z6953,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4211 u79 79) u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5279 u79 79),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2331 45),(R Z5721 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3046,(R (R Z7505 u24 24) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4386,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5404,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z5866 u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3242,(R (R Z7680 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z1018,(R Z4572 u112 112),Z1018,Z1018⟩,⟨(R Z1869 u104 104),Z5515,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2753,(R Z6572 u104 104),Z2753,Z2753⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R Z5219 u79 79),Z1341,Z1341⟩,⟨Z2211,Z5649,Z2211,Z2211⟩,⟨Z2961,Z7086,Z2961,Z2961⟩⟩,⟨⟨(R u103 Z345 103),(R Z4240 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1488 93),(R Z5308 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5750 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3082,Z7546,Z3082,Z3082⟩⟩,⟨⟨Z883,Z4459,Z883,Z883⟩,⟨(R Z1788 u39 39),Z5431,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R Z6000 u104 104),Z2626,Z2626⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7706 u28 28) u104 104),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4604 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z5537 u96 96) u112 112),Z1943,Z1943⟩,⟨Z2778,Z6680,Z2778,Z2778⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1375,(R Z5237 u79 79),Z1375,Z1375⟩,⟨Z2241,Z5670,Z2241,Z2241⟩,⟨Z2990,(R Z7241 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u78 Z491 78),Z4275,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5335 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2514 113),Z5783,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3098,(R (R (R Z7634 u24 24) u28 28) u88 88),Z3098,Z3098⟩⟩,⟨⟨Z930,Z4506,Z930,Z930⟩,⟨Z1821,Z5452,Z1821,Z1821⟩,⟨Z2663,(R (R Z6245 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3353,(R Z7753 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z1127,(R Z4676 u112 112),Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z5574,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2815,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2815,Z2815⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),Z4683,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5579 u112 112),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2820,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z179 72),Z3876,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1382 u28 28),(R Z5244 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2252 12),Z5677,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3000,Z7310,Z3000,Z3000⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4290,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1553,(R Z5352 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z5802 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3105,(R (R (R Z7639 u24 24) u28 28) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z936,(R Z4517 u96 96),Z936,Z936⟩,⟨Z1826,(R Z5460 u96 96),Z1826,Z1826⟩,⟨Z2669,(R (R Z6356 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R Z4707 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5603 u96 96) u112 112),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2852,(R Z6857 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4198 u79 79),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1408,(R (R Z5264 u79 79) u96 96),Z1408,Z1408⟩,⟨(R u45 Z2304 45),Z5706,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3032,Z7356,Z3032,Z3032⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4351 u112 112),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5377 u112 112),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z5855 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3205 u110 110),(R (R (R Z7662 u24 24) u88 88) u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z986,(R Z4547 u96 96),Z986,Z986⟩,⟨Z1852,Z5498,Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R Z5205 u79 79),Z1307,Z1307⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5638 u112 112),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u49 Z2895 49),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4219 u79 79),Z300,Z300⟩,⟨(R u29 Z1471 29),(R Z5284 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),(R Z5739 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3051,(R (R Z7510 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z746 u16 16),Z4410,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1736 u42 42),(R Z5410 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2591 49),Z5871,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3261,(R Z7688 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z1029,Z4580,Z1029,Z1029⟩,⟨(R u109 Z1905 109),Z5520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R Z6608 u104 104),Z2764,Z2764⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1348,(R (R Z5224 u79 79) u96 96),Z1348,Z1348⟩,⟨Z2222,(R Z5657 u96 96),Z2222,Z2222⟩,⟨Z2976,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4247 u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1495 93),Z5314,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z5758,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z907,Z4476,Z907,Z907⟩,⟨(R u103 Z1798 103),(R Z5438 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2648,Z6036,Z2648,Z2648⟩,⟨Z3321,(R Z7718 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1077 93),Z4611,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z5545,Z1957,Z1957⟩,⟨Z2783,(R Z6753 u28 28),Z2783,Z2783⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z4687,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z5585,Z2041,Z2041⟩,⟨(R u103 Z2827 103),(R Z6832 u28 28),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,(R Z5248 u79 79),Z1388,Z1388⟩,⟨(R u12 Z2262 12),Z5694,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3006,(R (R Z7334 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u12 Z517 12),Z4298,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1557 29),(R Z5358 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z5806,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7643 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,(R Z4529 u96 96),Z962,Z962⟩,⟨Z1830,Z5467,Z1830,Z1830⟩,⟨Z2673,(R (R Z6401 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3390,(R (R Z7802 u64 64) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,Z4722,Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R Z5607 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6903,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4202 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1412,(R Z5268 u79 79),Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z5712 u96 96) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R Z7382 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z580 12),Z4366,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5384,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z5859,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3209 u110 110),(R (R Z7669 u24 24) u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z993,(R Z4552 u96 96),Z993,Z993⟩,⟨Z1859,(R Z5502 u112 112),Z1859,Z1859⟩,⟨Z2736,(R (R Z6504 u28 28) u104 104),Z2736,Z2736⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1328 u28 28),(R Z5210 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5642,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u113 Z2933 113),(R Z6987 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4232 u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1475 29),(R Z5301 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3060,(R Z7515 u28 28),Z3060,Z3060⟩⟩,⟨⟨Z830,Z4445,Z830,Z830⟩,⟨(R u106 Z1752 106),Z5418,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2605 113),Z5942,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3295,(R Z7692 u28 28),Z3295,Z3295⟩⟩,⟨⟨(R Z1036 u88 88),Z4597,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5527 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2771,Z6632,Z2771,Z2771⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,(R (R Z5230 u79 79) u112 112),Z1354,Z1354⟩,⟨Z2230,(R Z5661 u96 96),Z2230,Z2230⟩,⟨Z2983,(R (R Z7203 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),(R Z4252 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z5321,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z5775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3091,(R (R Z7575 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z922,Z4492,Z922,Z922⟩,⟨(R u103 Z1809 103),Z5442,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2652,Z6084,Z2652,Z2652⟩,⟨Z3331,Z7734,Z3331,Z3331⟩⟩,⟨⟨Z1095,Z4615,Z1095,Z1095⟩,⟨(R (R Z1974 u104 104) u110 110),Z5553,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2787,(R (R Z6794 u24 24) u88 88),Z2787,Z2787⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R Z4696 u112 112),Z1164,Z1164⟩,⟨(R Z2051 u39 39),Z5592,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2831,Z6841,Z2831,Z2831⟩⟩,⟨⟨(R Z244 u77 77),Z3884,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1393,(R Z5254 u79 79),Z1393,Z1393⟩,⟨Z2276,(R Z5698 u112 112),Z2276,Z2276⟩,⟨Z3016,(R (R Z7338 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z522 12),Z4312,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1567 29),(R Z5363 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z5810 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3179 u64 64),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4534 u96 96) u112 112),Z970,Z970⟩,⟨Z1834,(R Z5476 u112 112),Z1834,Z1834⟩,⟨Z2677,(R (R (R Z6451 u24 24) u28 28) u88 88),Z2677,Z2677⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),Z4728,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2166 106),Z5615,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2871,(R Z6948 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z286 72),(R Z4208 u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1454,(R Z5274 u79 79),Z1454,Z1454⟩,⟨(R u109 Z2323 109),(R Z5716 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,(R (R Z7502 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4379 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5388,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5863 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3234 u64 64),(R (R Z7674 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4568,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R Z1866 u104 104),(R Z5510 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2749,Z6544,Z2749,Z2749⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,(R Z5216 u79 79),Z1335,Z1335⟩,⟨Z2199,(R Z5646 u112 112),Z2199,Z2199⟩,⟨Z2950,(R (R Z7083 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4236 u79 79) u112 112),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1484 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2440,(R Z5747 u96 96),Z2440,Z2440⟩,⟨(R (R Z3078 u28 28) u64 64),Z7525,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z5426 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7699 u28 28),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4601 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1936,(R Z5532 u96 96),Z1936,Z1936⟩,⟨Z2775,Z6664,Z2775,Z2775⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,(R Z5234 u79 79),Z1358,Z1358⟩,⟨Z2238,(R Z5667 u112 112),Z2238,Z2238⟩,⟨Z2987,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z455 u77 77),(R Z4270 u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1507 29),Z5326,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z5780 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3095,Z7615,Z3095,Z3095⟩⟩,⟨⟨Z927,Z4498,Z927,Z927⟩,⟨Z1818,(R Z5449 u112 112),Z1818,Z1818⟩,⟨Z2660,(R (R Z6188 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3341,(R Z7742 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z1118 u24 24),Z4620,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2016 103),Z5558,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,(R (R (R Z6818 u24 24) u28 28) u88 88),Z2802,Z2802⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R Z4702 u112 112),Z1186,Z1186⟩,⟨(R (R Z2055 u8 8) u39 39),Z5596,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,Z6849,Z2840,Z2840⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3963,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1400,(R (R Z5258 u79 79) u96 96),Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z5702,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3028,(R Z7343 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4330,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),(R Z5371 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z5815,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3183,(R (R Z7658 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z981,(R Z4542 u96 96),Z981,Z981⟩,⟨Z1838,(R Z5494 u112 112),Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R (R Z5197 u79 79) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2176 106),Z5621,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6956,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4212 u79 79) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5280 u79 79) u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2332 45),(R Z5722 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,(R (R Z7506 u24 24) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4399,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5405,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R Z5867 u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3244,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3244,Z3244⟩⟩,⟨⟨Z1019,Z4575,Z1019,Z1019⟩,⟨(R Z1870 u104 104),(R Z5516 u112 112),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,Z6576,Z2754,Z2754⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1344,(R Z5220 u79 79),Z1344,Z1344⟩,⟨Z2212,Z5650,Z2212,Z2212⟩,⟨Z2964,Z7089,Z2964,Z2964⟩⟩,⟨⟨(R u72 Z380 72),(R Z4242 u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),(R Z5309 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5751 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3083,Z7550,Z3083,Z3083⟩⟩,⟨⟨Z894,(R Z4470 u96 96),Z894,Z894⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨Z2628,Z6004,Z2628,Z2628⟩,⟨Z3317,(R (R Z7707 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u29 Z1050 29),Z4606,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1945,(R Z5538 u96 96),Z1945,Z1945⟩,⟨Z2779,Z6692,Z2779,Z2779⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3868,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1376,(R Z5238 u79 79),Z1376,Z1376⟩,⟨Z2242,Z5671,Z2242,Z2242⟩,⟨(R u106 Z2991 106),(R Z7265 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4276,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u93 Z1533 93),Z5339,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z5784,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3099,(R (R (R (R Z7635 u24 24) u28 28) u88 88) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z931,Z4510,Z931,Z931⟩,⟨Z1822,(R Z5454 u96 96),Z1822,Z1822⟩,⟨Z2665,(R (R Z6247 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3357,(R Z7769 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z1128,Z4677,Z1128,Z1128⟩,⟨(R u103 Z2022 103),Z5575,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),(R (R Z6822 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),Z4684,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5580 u112 112),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z6829 u28 28),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z186 72),Z3877,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1383 u28 28),(R Z5245 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2259,Z5678,Z2259,Z2259⟩,⟨Z3003,Z7311,Z3003,Z3003⟩⟩,⟨⟨Z512,Z4292,Z512,Z512⟩,⟨(R u29 Z1554 29),Z5353,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z5803,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7640 u24 24) u28 28) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z941,(R Z4518 u96 96),Z941,Z941⟩,⟨Z1827,(R Z5461 u96 96),Z1827,Z1827⟩,⟨Z2670,Z6368,Z2670,Z2670⟩,⟨Z3382,(R Z7781 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z1197 u88 88),(R Z4708 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5604 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2861 u64 64),Z6863,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4199 u79 79),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1409,(R (R Z5265 u79 79) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z5707,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3033,Z7364,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z567 12),(R Z4352 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5378,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R Z5856 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3206,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z988,(R Z4548 u96 96),Z988,Z988⟩,⟨Z1853,(R Z5499 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,(R Z5206 u79 79),Z1315,Z1315⟩,⟨(R (R u106 Z2184 106) u110 110),Z5639,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u49 Z2907 49),(R Z6982 u28 28),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z314,(R Z4220 u79 79),Z314,Z314⟩,⟨(R u29 Z1472 29),(R (R Z5298 u79 79) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R Z5740 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3052,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),Z4420,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1737 u42 42),(R Z5411 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2602 113),Z5872,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3263,(R (R Z7689 u28 28) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z1030,Z4583,Z1030,Z1030⟩,⟨(R u109 Z1906 109),(R Z5521 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z6612 u104 104),Z2768,Z2768⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,(R Z5225 u79 79),Z1349,Z1349⟩,⟨Z2223,(R (R Z5658 u96 96) u112 112),Z2223,Z2223⟩,⟨(R u106 Z2978 106),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z406,(R Z4248 u79 79),Z406,Z406⟩,⟨(R u93 Z1497 93),Z5315,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),Z5759,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3088,(R (R Z7571 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z908,Z4479,Z908,Z908⟩,⟨Z1799,Z5439,Z1799,Z1799⟩,⟨Z2649,(R (R Z6056 u24 24) u88 88),Z2649,Z2649⟩,⟨Z3323,(R (R Z7722 u28 28) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1082 93),Z4612,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R Z5546 u112 112),Z1969,Z1969⟩,⟨Z2784,(R Z6756 u104 104),Z2784,Z2784⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,Z4691,Z1148,Z1148⟩,⟨Z2042,Z5586,Z2042,Z2042⟩,⟨Z2828,(R Z6833 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,(R Z5249 u79 79),Z1390,Z1390⟩,⟨(R Z2263 u42 42),Z5695,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3009,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z518 12),Z4302,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1564 29),Z5360,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R Z5807 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,(R Z4530 u96 96),Z967,Z967⟩,⟨Z1831,(R Z5468 u112 112),Z1831,Z1831⟩,⟨Z2674,(R (R Z6404 u24 24) u88 88),Z2674,Z2674⟩,⟨Z3432,(R (R Z7811 u64 64) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z4723,Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5611,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6918,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z283,(R Z4203 u79 79),Z283,Z283⟩,⟨Z1441,(R Z5271 u79 79),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R Z5713 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,(R (R Z7489 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4369,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5385 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z5860,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3211,(R (R Z7671 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z999,Z4555,Z999,Z999⟩,⟨Z1860,Z5505,Z1860,Z1860⟩,⟨Z2742,(R Z6516 u28 28),Z2742,Z2742⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1329 u28 28),(R (R Z5211 u79 79) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2189,(R Z5643 u112 112),Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R Z7021 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4233 u79 79) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1476 29),(R Z5302 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5744 u96 96) u112 112),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3066,(R Z7516 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1755 106),(R Z5420 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2612 113),Z5946,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3301,(R (R Z7696 u28 28) u64 64),Z3301,Z3301⟩⟩,⟨⟨(R Z1037 u88 88),Z4598,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,Z5528,Z1924,Z1924⟩,⟨Z2772,Z6648,Z2772,Z2772⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R Z5231 u79 79),Z1355,Z1355⟩,⟨Z2235,(R Z5662 u96 96),Z2235,Z2235⟩,⟨(R u106 Z2984 106),(R Z7204 u28 28),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z5322 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z5776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3092,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z923,(R Z4494 u112 112),Z923,Z923⟩,⟨(R u103 Z1810 103),(R Z5443 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2653,Z6088,Z2653,Z2653⟩,⟨Z3333,Z7735,Z3333,Z3333⟩⟩,⟨⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z5554 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2791,Z6799,Z2791,Z2791⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z4698 u112 112),Z1167,Z1167⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5593 u112 112),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),Z6842,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1394,(R Z5255 u79 79),Z1394,Z1394⟩,⟨(R u106 Z2282 106),(R Z5699 u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3018,(R (R Z7340 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨(R u29 Z1568 29),(R Z5364 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z5811,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3180 u64 64),(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z971,(R (R Z4535 u96 96) u112 112),Z971,Z971⟩,⟨Z1835,Z5478,Z1835,Z1835⟩,⟨Z2678,(R (R (R Z6452 u24 24) u28 28) u88 88),Z2678,Z2678⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),Z4731,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2170 106),Z5616,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2877,Z6949,Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4209 u79 79) u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5275 u79 79),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2325 109),(R Z5719 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3044,(R (R Z7503 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4380 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5389,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z5864 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3235 u64 64),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4570 u112 112),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1867 u104 104),Z5511,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,Z6548,Z2750,Z2750⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1336,(R (R Z5217 u79 79) u112 112),Z1336,Z1336⟩,⟨Z2209,Z5647,Z2209,Z2209⟩,⟨Z2953,(R Z7084 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4238 u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1485 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),(R Z5748 u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3079,Z7529,Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1786 u39 39),Z5429,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z5992,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7704 u28 28) u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4602 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1937,(R Z5533 u96 96),Z1937,Z1937⟩,⟨Z2776,Z6668,Z2776,Z2776⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R Z5235 u79 79),Z1359,Z1359⟩,⟨Z2239,Z5668,Z2239,Z2239⟩,⟨(R u106 Z2988 106),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z459,(R Z4272 u96 96),Z459,Z459⟩,⟨(R u29 Z1509 29),(R Z5329 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R Z5781 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3096,(R Z7617 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z928,Z4502,Z928,Z928⟩,⟨Z1819,Z5450,Z1819,Z1819⟩,⟨Z2661,(R Z6192 u28 28),Z2661,Z2661⟩,⟨Z3351,(R (R Z7747 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4674 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5572 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2805,(R (R Z6819 u24 24) u88 88),Z2805,Z2805⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R Z4703 u112 112),Z1187,Z1187⟩,⟨(R Z2056 u8 8),(R Z5598 u96 96),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4190 u79 79),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1402,(R (R Z5259 u79 79) u96 96),Z1402,Z1402⟩,⟨(R u45 Z2300 45),Z5703,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3029,(R Z7344 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4346,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),(R Z5372 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z5816,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3195,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z983,(R Z4543 u96 96),Z983,Z983⟩,⟨Z1846,Z5495,Z1846,Z1846⟩,⟨(R u113 Z2708 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R Z5199 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2177 106),Z5622,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z6971 u24 24) u28 28) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4215 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1468 29),(R Z5281 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R Z5723 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,(R (R Z7507 u24 24) u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4402 u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1733 u42 42),Z5406,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2588 49),(R Z5868 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3258,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z1023,Z4576,Z1023,Z1023⟩,⟨Z1871,Z5517,Z1871,Z1871⟩,⟨Z2757,Z6580,Z2757,Z2757⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1345,(R Z5221 u79 79),Z1345,Z1345⟩,⟨Z2214,Z5652,Z2214,Z2214⟩,⟨(R Z2970 u42 42),Z7092,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4243 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),(R Z5310 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5752 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3084,(R Z7551 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z900,(R Z4471 u96 96),Z900,Z900⟩,⟨(R Z1791 u39 39),Z5433,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2645,Z6008,Z2645,Z2645⟩,⟨Z3318,(R (R Z7710 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u29 Z1057 29),Z4607,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1948,(R Z5539 u96 96),Z1948,Z1948⟩,⟨Z2780,Z6696,Z2780,Z2780⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3873,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1378,(R Z5241 u79 79),Z1378,Z1378⟩,⟨Z2248,Z5674,Z2248,Z2248⟩,⟨(R u106 Z2992 106),(R Z7277 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4277,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5343,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2516 113),Z5786,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3100,(R (R (R Z7636 u24 24) u28 28) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z932,(R Z4514 u96 96),Z932,Z932⟩,⟨Z1823,(R Z5455 u96 96),Z1823,Z1823⟩,⟨Z2666,(R (R Z6248 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3372,(R Z7770 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z1131,Z4679,Z1131,Z1131⟩,⟨(R u103 Z2023 103),Z5576,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2817,(R (R Z6823 u24 24) u88 88),Z2817,Z2817⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),Z4685,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5583,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2822,(R Z6830 u28 28),Z2822,Z2822⟩⟩,⟨⟨(R Z191 u76 76),Z3878,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1384 u28 28),(R Z5246 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2260 12),Z5679,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3004,Z7314,Z3004,Z3004⟩⟩,⟨⟨(R u12 Z513 12),(R Z4294 u112 112),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1555 29),Z5354,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z5804,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7641 u24 24) u28 28) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z959,(R Z4519 u96 96),Z959,Z959⟩,⟨Z1828,(R Z5462 u96 96),Z1828,Z1828⟩,⟨Z2671,Z6388,Z2671,Z2671⟩,⟨Z3384,(R Z7797 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),Z4719,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5605 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6868 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4200 u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1410,(R (R Z5266 u79 79) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R Z5708 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3034,(R Z7370 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z569 12),Z4358,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5380,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z5857,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3207 u110 110),(R (R (R Z7664 u24 24) u88 88) u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z989,(R Z4550 u96 96),Z989,Z989⟩,⟨Z1854,(R Z5500 u112 112),Z1854,Z1854⟩,⟨Z2731,(R (R Z6488 u24 24) u88 88),Z2731,Z2731⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1316,(R Z5208 u79 79),Z1316,Z1316⟩,⟨(R (R u106 Z2185 106) u110 110),Z5640,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u49 Z2908 49),(R (R Z6984 u28 28) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z317,(R Z4230 u79 79),Z317,Z317⟩,⟨(R u29 Z1473 29),(R Z5299 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z5741 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,(R Z7512 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R Z748 u16 16),(R Z4426 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u106 Z1749 106),Z5416,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2603 113),(R (R Z5906 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3291,(R Z7690 u28 28),Z3291,Z3291⟩⟩,⟨⟨Z1031,Z4586,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5522,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,(R Z6616 u104 104),Z2769,Z2769⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3853,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,(R Z5226 u79 79),Z1350,Z1350⟩,⟨Z2224,(R Z5659 u96 96),Z2224,Z2224⟩,⟨Z2979,(R Z7157 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),(R Z4250 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5316 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2505 49),Z5760,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3089,(R (R Z7572 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z920,Z4490,Z920,Z920⟩,⟨Z1800,Z5440,Z1800,Z1800⟩,⟨Z2650,(R Z6060 u28 28),Z2650,Z2650⟩,⟨Z3325,(R (R Z7732 u28 28) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1083 93),Z4613,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5548,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2785,(R (R Z6767 u24 24) u88 88),Z2785,Z2785⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1160,Z4692,Z1160,Z1160⟩,⟨Z2044,(R Z5587 u96 96),Z2044,Z2044⟩,⟨(R u103 Z2829 103),Z6839,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,(R Z5252 u79 79),Z1391,Z1391⟩,⟨(R u106 Z2270 106),Z5696,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3011,(R (R Z7336 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z519 12),Z4306,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1565 29),Z5361,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R Z5808 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7645 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z968,(R Z4531 u96 96),Z968,Z968⟩,⟨Z1832,Z5470,Z1832,Z1832⟩,⟨Z2675,Z6428,Z2675,Z2675⟩,⟨Z3433,(R (R Z7817 u64 64) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z4726,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2164 106),(R Z5612 u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2867,(R (R Z6920 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4206 u79 79),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1443,(R (R Z5272 u79 79) u112 112),Z1443,Z1443⟩,⟨(R u109 Z2320 109),(R Z5714 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,Z7494,Z3041,Z3041⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4377 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5386,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z5861,Z2575,Z2575⟩,⟨(R Z3232 u64 64),(R (R (R Z7672 u24 24) u64 64) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1005,Z4556,Z1005,Z1005⟩,⟨Z1864,Z5507,Z1864,Z1864⟩,⟨Z2744,Z6536,Z2744,Z2744⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R Z1330 u28 28),(R Z5212 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,(R Z5644 u112 112),Z2197,Z2197⟩,⟨Z2942,Z7054,Z2942,Z2942⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4234 u79 79) u112 112),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1477 29),(R (R Z5303 u79 79) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7522,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1756 106),Z5422,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2613 113),(R Z5950 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3311 u112 112),(R (R Z7697 u28 28) u104 104),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R Z1038 u88 88),Z4599,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1927,Z5530,Z1927,Z1927⟩,⟨Z2773,Z6656,Z2773,Z2773⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R Z5232 u79 79),Z1356,Z1356⟩,⟨Z2236,Z5663,Z2236,Z2236⟩,⟨Z2985,(R (R Z7215 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z446 65),Z4258,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1504 29),Z5323,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z5777,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3093,(R (R Z7580 u28 28) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z924,(R Z4495 u112 112),Z924,Z924⟩,⟨Z1811,Z5445,Z1811,Z1811⟩,⟨Z2654,Z6096,Z2654,Z2654⟩,⟨Z3335,(R Z7740 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z1116 u24 24),Z4618,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5556,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2794,(R (R Z6806 u24 24) u88 88),Z2794,Z2794⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R Z4699 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5594,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z6847 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z257,Z3886,Z257,Z257⟩,⟨Z1395,(R Z5256 u79 79),Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5700 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3023,(R (R Z7341 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z554,Z4322,Z554,Z554⟩,⟨(R u29 Z1569 29),(R Z5367 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),Z5812,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3181 u64 64),(R (R Z7653 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,(R (R Z4536 u96 96) u112 112),Z979,Z979⟩,⟨Z1836,Z5479,Z1836,Z1836⟩,⟨Z2679,(R (R Z6456 u24 24) u88 88),Z2679,Z2679⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z4732,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),Z5619,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2887 u104 104),Z6952,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4210 u79 79) u96 96),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5276 u79 79),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z5720 u96 96) u112 112),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3045,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4384,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5403 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z5865 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3237,(R (R Z7678 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1017,(R Z4571 u112 112),Z1017,Z1017⟩,⟨Z1868,Z5512,Z1868,Z1868⟩,⟨Z2751,(R Z6568 u64 64),Z2751,Z2751⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,(R Z5218 u79 79),Z1337,Z1337⟩,⟨Z2210,Z5648,Z2210,Z2210⟩,⟨Z2959,Z7085,Z2959,Z2959⟩⟩,⟨⟨(R u103 Z342 103),(R Z4239 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1486 93),(R Z5307 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2457 u16 16),(R Z5749 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3080,Z7533,Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4458,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u39 39),Z5430,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R (R Z7705 u28 28) u104 104),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1042,(R Z4603 u112 112),Z1042,Z1042⟩,⟨Z1940,(R Z5536 u96 96),Z1940,Z1940⟩,⟨Z2777,(R Z6672 u64 64),Z2777,Z2777⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z5236 u79 79) u96 96),Z1360,Z1360⟩,⟨Z2240,Z5669,Z2240,Z2240⟩,⟨(R u106 Z2989 106),(R Z7239 u28 28),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z462 12),Z4274,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1531 93),Z5334,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R Z5782 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3097,(R (R (R Z7633 u24 24) u28 28) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z929,Z4503,Z929,Z929⟩,⟨Z1820,Z5451,Z1820,Z1820⟩,⟨Z2662,Z6216,Z2662,Z2662⟩,⟨Z3352,Z7748,Z3352,Z3352⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4675 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2020 103),Z5573,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2810 u39 39),(R (R Z6820 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z4704 u112 112),Z1193,Z1193⟩,⟨Z2083,(R Z5599 u96 96),Z2083,Z2083⟩,⟨Z2843,(R Z6855 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z270 u8 8),(R Z4194 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1406,(R (R Z5262 u79 79) u96 96),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z5704,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3030,(R Z7347 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4347,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5373,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2551 113),(R Z5853 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3199,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z984,(R Z4544 u96 96),Z984,Z984⟩,⟨Z1847,Z5496,Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),(R (R Z5203 u79 79) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2178 106),Z5623,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z6974 u24 24) u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z292,(R Z4216 u79 79),Z292,Z292⟩,⟨(R u29 Z1469 29),(R Z5282 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z5724 u96 96),Z2382,Z2382⟩,⟨Z3049,(R (R Z7508 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4403 u112 112),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R Z1734 u42 42),Z5407,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2589 49),Z5869,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3259,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3259,Z3259⟩⟩,⟨⟨Z1024,Z4578,Z1024,Z1024⟩,⟨(R u45 Z1879 45),Z5518,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2762,(R Z6600 u64 64),Z2762,Z2762⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1346,(R Z5222 u79 79),Z1346,Z1346⟩,⟨Z2217,(R Z5653 u96 96),Z2217,Z2217⟩,⟨Z2973,Z7093,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4244 u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1492 93),(R Z5311 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5755,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3085,Z7555,Z3085,Z3085⟩⟩,⟨⟨Z901,Z4474,Z901,Z901⟩,⟨(R u103 Z1796 103),Z5434,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2646,Z6012,Z2646,Z2646⟩,⟨Z3319,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1070 93),Z4608,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R Z5540 u96 96),Z1949,Z1949⟩,⟨Z2781,(R Z6712 u64 64),Z2781,Z2781⟩,Z3615⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3874,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1380,(R (R Z5242 u79 79) u112 112),Z1380,Z1380⟩,⟨(R u12 Z2249 12),(R Z5675 u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2994,(R (R Z7308 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u78 Z502 78),Z4278,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1535 93),(R Z5347 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z5787,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3101,(R (R (R Z7637 u24 24) u28 28) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z933,(R Z4515 u96 96),Z933,Z933⟩,⟨Z1824,(R Z5458 u96 96),Z1824,Z1824⟩,⟨Z2667,(R Z6251 u28 28),Z2667,Z2667⟩,⟨Z3373,(R (R Z7775 u64 64) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z1139,Z4680,Z1139,Z1139⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5577 u112 112),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2818,(R (R Z6824 u24 24) u88 88),Z2818,Z2818⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34780 ok34780)
