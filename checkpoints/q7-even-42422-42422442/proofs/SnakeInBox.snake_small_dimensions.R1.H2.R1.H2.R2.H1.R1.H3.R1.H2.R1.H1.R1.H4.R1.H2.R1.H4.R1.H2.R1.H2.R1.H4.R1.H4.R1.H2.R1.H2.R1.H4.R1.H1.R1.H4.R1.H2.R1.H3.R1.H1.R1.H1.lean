import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s41536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 9076861011850404134926) (lf 57349)) (node (lf 128105521160357) (lf 112163273637964) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 7527082315773431414812) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 85221681184782) (lf 15638257865) (lf 15638257865))) (node (node (lf 109960357789828) (lf 3547567) (lf 7674674288259443916838) (lf 109960357789828)) (node (lf 167133284139054) (lf 1135007172595253302) (lf 167133284139054) (lf 167133284139054)) (node (lf 12470512451469747699730) (lf 819750800967778350) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203907735727) (lf 1130531060825522212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147925125) (lf 3252619) (lf 1098992666072973382) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 11275567132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 7527091332868290822190) (lf 1728715) (lf 1728715)) (node (lf 2007221) (lf 127553751547974) (lf 2007221) (lf 2007221))) (node (node (lf 12953313437) (lf 16912769148) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 1130484879457419272) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 1153002877594271752) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3424537) (lf 8560226080294565445652) (lf 1335431)) (node (lf 15772000427) (lf 878300894926897196) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 819747501761806366) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130504671472320532) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 3490125) (lf 9076861025044543668262) (lf 42334217805837)) (node (lf 64325255864341) (lf 1135012670153392192) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184308372) (lf 918844286421270600) (lf 134155184308372) (lf 134155184308372)) (node (lf 7584211025) (lf 1130522264866586662) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 3441023) (lf 8707836094666878156880) (lf 118209782210711)) (node (lf 12953526441) (lf 98966650126366) (lf 12953526441) (lf 12953526441)) (node (lf 15101304989) (lf 9372080992216517935150) (lf 15101304989) (lf 15101304989)) (node (lf 16577880247) (lf 1062963871671484496) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 864780749122306076) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 131954281152576) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1130522262853320712) (lf 1925283) (lf 1925283)) (node (lf 69826975227999) (lf 1044909887320522760) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 972859988790263830) (lf 2483200005)) (node (lf 1062952877763674276) (lf 878307492130979886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815628) (lf 9297942726354516951070) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127639725) (lf 747682760361295894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 1153040264211398712) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 963882483530252364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1144052855092527228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837160) (lf 1130522266074546232) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5973155861) (lf 11678277678) (lf 9076861052532334362712) (lf 5973155861)) (node (lf 1564843) (lf 13691584588) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 7896107283534492270646) (lf 17114603743) (lf 17114603743)) (node (lf 16577896681) (lf 140751985139800) (lf 16577896681) (lf 16577896681))) (node (node (lf 8412490009117514285188) (lf 1144021518205829148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 698140415009931276) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002305) (lf 1153049057083326472) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 972867685371641892) (lf 4764852231)) (node (lf 131403384971431) (lf 918833285130780707) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 7896107270340352737310) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 1130534358420930582) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 3178861) (lf 1098992666072973380) (lf 10134659219)) (node (lf 101717107957927) (lf 1144031964036055126) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843417) (lf 7527136367765052981292) (lf 1843417) (lf 1843417)) (node (lf 68727329300533) (lf 127553751547972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606860) (lf 13690830883) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 139649520484396) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 9371864833728054919240) (lf 15101321425) (lf 15101321425)) (node (lf 17248886969) (lf 1130538762238869612) (lf 17248886969) (lf 17248886969))) (node (node (lf 100617059360903) (lf 963877533244899358) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 900812294920405020) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 1130533258238197772) (lf 6912794663) (lf 6912794663)) (node (lf 141303419248833) (lf 1153035863212032012) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 7969669061156398088212) (lf 286727)) (node (lf 1044936279962468516) (lf 123158389915744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557846040777) (lf 7527136358968959959068) (lf 127557846040777) (lf 127557846040777)) (node (lf 15638241481) (lf 1130522263255973902) (lf 15638241481) (lf 15638241481))) (node (node (lf 109962438189188) (lf 3260741) (lf 972868784883269670) (lf 109962438189188)) (node (lf 12282405043) (lf 1144014369366499382) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 900818892795478068) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1098968479434702884) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691241495) (lf 3449251) (lf 1062968266563715142) (lf 3691241495)) (node (lf 4362543159) (lf 100066027552796) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 9371765740242601426990) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 130852286480454) (lf 2023543) (lf 2023543))) (node (node (lf 12886196380) (lf 17046683715) (lf 12886196380) (lf 12886196380)) (node (lf 4228309039) (lf 105565330604086) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130493675550572552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347516) (lf 7969669054559328321544) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3473693) (lf 9076861015148939018260) (lf 1597579)) (node (lf 3020251173) (lf 878307491996762156) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 1144006674933071902) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 137998641971220) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 3293523) (lf 972878680487919672) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 1144021520621748288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1135017068535447624) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161873) (lf 1130533259983028262) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870386419851410) (lf 10940022812) (lf 8707908152260916215888) (lf 963870386419851410)) (node (lf 499739) (lf 112160789856286) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 8855301945472603127860) (lf 16980353229) (lf 16980353229)) (node (lf 16577781975) (lf 1130538760359821392) (lf 16577781975) (lf 16577781975))) (node (node (lf 10773348927599370608674) (lf 900827138327379996) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130533257969762312) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902398014) (lf 972852292208869384) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 8560226081394077073430) (lf 10000343173)) (node (lf 1062952877763625100) (lf 918841538044854318) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966988943) (lf 8855247890182446678046) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 137998776172566) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 1153055657374416952) (lf 9961448981879698046982)) (node (lf 31339772796967) (lf 1080976073842098252) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 7379508371979579588652) (lf 1777753) (lf 1777753)) (node (lf 1153054011597586640) (lf 1071957876786708536) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1261056277933637652) (lf 12080930868) (lf 9076861061328427384936) (lf 1261056277933637652)) (node (lf 1466523) (lf 16912810108) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9371864823832450269238) (lf 14967038111) (lf 14967038111)) (node (lf 17249001689) (lf 1071984265065775208) (lf 17249001689) (lf 17249001689))) (node (node (lf 30239724199943) (lf 783713201077731358) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940559313576148996) (lf 139653010145376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 828747552983023628) (lf 16443547813) (lf 16443547813)) (node (lf 141304358904033) (lf 7674512144379207122956) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 972867685371658276) (lf 9597689991)) (node (lf 1071961176664260774) (lf 1135006070465912884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271053890756680) (lf 8855355976573503766558) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574767) (lf 140747554906134) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 1062968266563715140) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1080987066810892384) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 7896107278036934131756) (lf 761939) (lf 761939)) (node (lf 1675403390463279156) (lf 130852286480452) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 121506572181645) (lf 14362001443) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 109962840309806) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 9371909871923351961676) (lf 17248821469) (lf 17248821469)) (node (lf 1153056760913526968) (lf 1108016360619688046) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 6715398561535624495238) (lf 1144021518340046878) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 1144006674798854172) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1107970729880502284) (lf 16577847527) (lf 16577847527)) (node (lf 3195139) (lf 1153051256375050252) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 7674674278363839266836) (lf 77978150488493595035746308)) (node (lf 1044936279962452104) (lf 138551552704636) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874766045320) (lf 9371846795140289593372) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175145129) (lf 1130533258372415502) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885804043) (lf 3211591) (lf 140748629000230) (lf 2885804043)) (node (lf 16308953267) (lf 918839882200670272) (lf 16308953267) (lf 16308953267)) (node (lf 16443400341) (lf 900819992307105846) (lf 16443400341) (lf 16443400341)) (node (lf 17114718383) (lf 140754334023716) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327047) (lf 3391869) (lf 1062977062656868422) (lf 30238650327047)) (node (lf 101717107974313) (lf 117658213859356) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 7896107279136445759534) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162455) (lf 135250333057094) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15033958558) (lf 878288799225069596) (lf 15033958558) (lf 15033958558)) (node (lf 8523341871) (lf 123157516910646) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1130504670667014152) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 7674593206973476683784) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3408159) (lf 7674674279463350894614) (lf 1089541)) (node (lf 7315234829) (lf 918841537910636588) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 7527046288075924013086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 1130522263658627092) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552966797) (lf 3490135) (lf 972878680487936056) (lf 112711552966797)) (node (lf 101716973625493) (lf 963880284506996808) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1135019267558703180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363561) (lf 1130538757541249062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675913) (lf 10603749406) (lf 8781713142954398154832) (lf 1543675913)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 7896125296833490157620) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 1130531064315183192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95119098552453) (lf 963856087936163868) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559289) (lf 139651399532616) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1130537656016338952) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099734106334) (lf 7969930263337716285448) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 1153040261929697302) (lf 11074183301)) (node (lf 7449468971) (lf 1144009973803499566) (lf 7449468971) (lf 7449468971)) (node (lf 130856783577290) (lf 7896026205547059920926) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104127590605) (lf 1130517865746268182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911367) (lf 3228003) (lf 129749620408388) (lf 96217938911367)) (node (lf 65424767508503) (lf 1144026463994478659) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 8855247897879028072492) (lf 6510288969) (lf 6510288969)) (node (lf 16577896691) (lf 140754334187576) (lf 16577896691) (lf 16577896691))) (node (node (lf 221203) (lf 12214362166) (lf 1153056760375722092) (lf 221203)) (node (lf 2056347) (lf 100067101294636) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 7896125303430559924288) (lf 1843297) (lf 1843297)) (node (lf 16577667257) (lf 1108013062084804712) (lf 16577667257) (lf 16577667257))) (node (node (lf 10847144907794593103878) (lf 864777994370547742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 756691609286066204) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 137998105100300) (lf 7986815079) (lf 7986815079)) (node (lf 17249050849) (lf 1153022669072302092) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 7969930278730879074340) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 864791194952532022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 9298239963929923944478) (lf 15101206729) (lf 15101206729)) (node (lf 13503584176538450182190) (lf 1130504672546062372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 29139004465157) (lf 3482023) (lf 1062977062656868420) (lf 29139004465157)) (node (lf 105015642742935) (lf 1135039055815114819) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 9371864818334892130348) (lf 1810643) (lf 1810643)) (node (lf 16443662517) (lf 135250333057092) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 131953073193006) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 137997836312584) (lf 17248821457) (lf 17248821457)) (node (lf 1153055660596461752) (lf 1130538762775740532) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 8486322024707295297670) (lf 98967322124340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 9371720694350722990108) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130485979371716622) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8560027918612425900046) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 972858889278619668) (lf 1335429)) (node (lf 7181033515) (lf 783720904101576748) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 9371864809538799108124) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1130538755930636302) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3162443) (lf 9002947947960004640806) (lf 13624270987)) (node (lf 64324987412517) (lf 963877535526600768) (lf 64324987412517) (lf 64324987412517)) (node (lf 120960776290452) (lf 1135007172930797622) (lf 120960776290452) (lf 120960776290452)) (node (lf 62129856946257) (lf 91269867552806) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 3539325) (lf 140753326932038) (lf 118208171532435)) (node (lf 12416639145) (lf 139648446742556) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 9371864819434403758126) (lf 8389369885) (lf 8389369885)) (node (lf 13798732086116386390070) (lf 972891879123910736) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 352291) (lf 783715955829489692) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 109964048269376) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 137997836664840) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345000124) (lf 1153022668803866632) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 1153022669743390742) (lf 4630585349)) (node (lf 130303739125925) (lf 1144021519279570988) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 9371720695450234617886) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091627) (lf 1071941933398343700) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828892453707914) (lf 3473755) (lf 8560226100085774745656) (lf 918828892453707914)) (node (lf 134702322458773) (lf 1135017070347386952) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1144031964371599446) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057856721) (lf 101165472202808) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972877321) (lf 11544059948) (lf 1153056758496673872) (lf 5972877321)) (node (lf 1548459) (lf 12080971828) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 9298239976024551850036) (lf 6376054815) (lf 6376054815)) (node (lf 140204310192311) (lf 1130534362850115672) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 1134992876326379548) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 138552156323916) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 140754333794312) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 8560262102494514708488) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 7674674287159932289060) (lf 2617319431)) (node (lf 7449468943) (lf 864790088998453300) (lf 7449468943) (lf 7449468943)) (node (lf 130856783577230) (lf 7527136360068471586846) (lf 130856783577230) (lf 130856783577230)) (node (lf 9298240007368016167116) (lf 1130531059885998102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783713206178758790) (lf 3211625) (lf 972891874627551300) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 1080981571400237142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 7527091331768779194412) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 138002668585028) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 117659287601196) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 8855401031261475225664) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16443580633) (lf 1130534364192292972) (lf 16443580633) (lf 16443580633))) (node (node (lf 96218610196615) (lf 918823944785068062) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 7526983236581629083676) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 1130522263121756172) (lf 7449927751) (lf 7449927751)) (node (lf 141304224555201) (lf 7969930265536739541004) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188989884648439812) (lf 3408193) (lf 1153035864822644772) (lf 1188989884648439812)) (node (lf 7583834157) (lf 918834384642531382) (lf 7583834157) (lf 7583834157)) (node (lf 132505178579145) (lf 900814494748966956) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 137999715713060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925139) (lf 3277173) (lf 140753461166148) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1144052854756982908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 7084360467899201519662) (lf 1827027) (lf 1827027)) (node (lf 2072821) (lf 114359611818054) (lf 2072821) (lf 2072821))) (node (node (lf 12819095703) (lf 16107044899) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 1130480481410842632) (lf 827459) (lf 827459)) (node (lf 2072827) (lf 5534689829625983565832) (lf 2072827) (lf 2072827))) (node (node (lf 101716168335497) (lf 109962438402120) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 7527055294175667142684) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 828747553117241358) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3449251) (lf 140747018371086) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 1153052356020912142) (lf 286725)) (node (lf 128104447385737) (lf 117659019796566) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 8855247889082935050268) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257833) (lf 137998239318030) (lf 15638257833) (lf 15638257833))) (node (node (lf 900812293645844612) (lf 3178821) (lf 1153022670817132582) (lf 900812293645844612)) (node (lf 1466419) (lf 1135007169977540662) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 900815594260594734) (lf 1761491) (lf 1761491)) (node (lf 16175194287) (lf 1062939682415673380) (lf 16175194287) (lf 16175194287))) (node (node (lf 810733704834072708) (lf 3277175) (lf 1107999865461932102) (lf 810733704834072708)) (node (lf 1515577) (lf 94568469331996) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 7896026214343152943150) (lf 2056403) (lf 2056403)) (node (lf 16980549861) (lf 138004279394374) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100797085) (lf 16912449603) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 131953475846196) (lf 4362592303) (lf 4362592303)) (node (lf 876611) (lf 698140414741495816) (lf 876611) (lf 876611)) (node (lf 68727329366109) (lf 6789077433839769534472) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597575) (lf 3375389) (lf 8707800032884510294036) (lf 1597575)) (node (lf 11745452171) (lf 819749701120606252) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 900812295054622750) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 85222083821588) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 3539277) (lf 1153052357631524902) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 1135012667535679552) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 963880282695057480) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 1044926383417786406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 3506559) (lf 8781623070961850581072) (lf 118209782145159)) (node (lf 864792845495992488) (lf 100066161770526) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810637) (lf 7527091336166825705524) (lf 1810637) (lf 1810637)) (node (lf 17114783975) (lf 1130533262801600592) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 864776894858919964) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 138551351017536) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 1044920334828765192) (lf 1990851) (lf 1990851)) (node (lf 69826975227967) (lf 1107960283043233800) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 1044917583901933590) (lf 4630683653)) (node (lf 1062944631225090188) (lf 900815587817930787) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730827) (lf 9371729702649489375262) (lf 16040730827) (lf 16040730827)) (node (lf 130307900154029) (lf 1130494776001740822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1215988393071165446) (lf 3408225) (lf 9076861034940148318264) (lf 1215988393071165446)) (node (lf 9002857884217955877012) (lf 1008918477656555596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 6715398563727063498796) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1085498367919587536) (lf 1130531062167699512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5973155849) (lf 11677491246) (lf 1153051261475323992) (lf 5973155849)) (node (lf 1564827) (lf 14362673238) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 7896125297933001785398) (lf 15101321375) (lf 15101321375)) (node (lf 16577896665) (lf 140754334449752) (lf 16577896665) (lf 16577896665))) (node (node (lf 8412526037914533249156) (lf 92369916772382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 139652339056726) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241445) (lf 738675560435449868) (lf 15638241445) (lf 15638241445)) (node (lf 17249067249) (lf 9076861008551869251592) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 1044925280483311652) (lf 2617434119)) (node (lf 105015105872015) (lf 918833285130903604) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 8855337962174994251806) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 1130537656955863062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 3195245) (lf 1107999865461932100) (lf 12013707411)) (node (lf 101717107957911) (lf 1144031961552699459) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777865) (lf 8855301941074556616748) (lf 1777865) (lf 1777865)) (node (lf 1675407238955417700) (lf 138004279394372) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312397) (lf 13691543628) (lf 10537312397) (lf 10537312397)) (node (lf 8389107765) (lf 98967723868206) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 8855401035659521736776) (lf 17248821471) (lf 17248821471)) (node (lf 17248755897) (lf 140754334613612) (lf 17248755897) (lf 17248755897))) (node (node (lf 127005875364007) (lf 1134996726899245086) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 918826693429919772) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1071941932861472780) (lf 16040927463) (lf 16040927463)) (node (lf 9482770506746634698944) (lf 8707836057283482812428) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 1153003977911222292) (lf 548871)) (node (lf 1044928033423917192) (lf 131954482937968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118761216090248) (lf 8855301932278463594524) (lf 118761216090248) (lf 118761216090248)) (node (lf 15638241449) (lf 1044920335231418382) (lf 15638241449) (lf 15638241449))) (node (node (lf 1138699) (lf 3293509) (lf 140748628983846) (lf 1138699)) (node (lf 12148170899) (lf 1144021519950659638) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 918833291304992820) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 1130537657895387172) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 3187075) (lf 1098997064119550022) (lf 5838725143)) (node (lf 4362543157) (lf 105563585773596) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 7527136368864564609070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 138004682096710) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033680028) (lf 17047249022) (lf 15033680028) (lf 15033680028)) (node (lf 4228309023) (lf 109963377180726) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 747682759421771784) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675216444) (lf 1153003977105915912) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3490077) (lf 7674584207470803320854) (lf 1335443)) (node (lf 7315234859) (lf 900827139401121836) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 6420241643651337650206) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 936833944576983060) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049477) (lf 3359063) (lf 1062950674377506872) (lf 95118293049477)) (node (lf 101716973740197) (lf 918844280247222339) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907527) (lf 1144024267790205000) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192107241) (lf 1071947981182058534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870385950048390) (lf 10469531676) (lf 9003056057440805912656) (lf 963870385950048390)) (node (lf 1007677) (lf 117658348077086) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 9298023803242437673012) (lf 14832738461) (lf 14832738461)) (node (lf 16577781943) (lf 140751448268880) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348923200854310916) (lf 918823944650850332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575929) (lf 123158724870216) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 1071941932593037320) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544365527102) (lf 1044909887320539144) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 9076734915458884042774) (lf 11074084997)) (node (lf 1433647) (lf 1080971124630487086) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 7084369466302363254814) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091597) (lf 85222218055702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938911371) (lf 3539297) (lf 114354578571332) (lf 96217938911371)) (node (lf 65424767508531) (lf 1135019264605519939) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348809) (lf 7527082324569524437036) (lf 53332287348809) (lf 53332287348809)) (node (lf 1990771) (lf 1130534360702631992) (lf 1990771) (lf 1990771))) (node (node (lf 1261056277933637640) (lf 12080144436) (lf 9076870070726705397868) (lf 1261056277933637640)) (node (lf 2056371) (lf 17047027838) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 9371954895824997842998) (lf 2089183) (lf 2089183)) (node (lf 17249001657) (lf 1130534363923857512) (lf 17249001657) (lf 17249001657))) (node (node (lf 56628540203047) (lf 878297595452440606) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512599404548) (lf 138554572243056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008067021611172) (lf 85221546950668) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358904001) (lf 8707538819708075819020) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 1044925280483328036) (lf 10134560903)) (node (lf 1071952929991475342) (lf 1135014320561684532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 9298077834343338311710) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324271) (lf 140754333909014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 3285391) (lf 1098997064119550020) (lf 1220629)) (node (lf 100617327796375) (lf 1080987068958376032) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 7896125292435443646508) (lf 778315) (lf 778315)) (node (lf 1675407238955302964) (lf 138004682096708) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 112161863598126) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 9298239989218691383372) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153056760913395896) (lf 1130538762373087342) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 8486322024707362447522) (lf 94569275613228) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 6641602571436743295004) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 140747891376140) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 6789077437138304417806) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 7969822183543728963604) (lf 1106053)) (node (lf 1400875) (lf 139649252048931) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045320) (lf 7896125283639350624284) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789159081) (lf 1071941932995690510) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 3227975) (lf 7969930279830390702118) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 918841539252813888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482329) (lf 963870387090407478) (lf 16443482329) (lf 16443482329)) (node (lf 9372026984762366017710) (lf 1130504672680280102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 3416479) (lf 1108013059601662022) (lf 47832447049751)) (node (lf 12416639157) (lf 123155772080156) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 9298059828740921819182) (lf 6510321693) (lf 6510321693)) (node (lf 69826975162423) (lf 138005219033158) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15033958556) (lf 107213659275292) (lf 15033958556) (lf 15033958556)) (node (lf 8523341855) (lf 131953610063926) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 85221278515208) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 828737102924939272) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3440927) (lf 7969822184643240591382) (lf 872488965)) (node (lf 59926403915789) (lf 1080971124496269356) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 7895981169550786134046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1130531059751780372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 774704907278172292) (lf 3539287) (lf 1107986671322316856) (lf 774704907278172292)) (node (lf 134702591025317) (lf 1080973869248479299) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 1144026466813460556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192074449) (lf 140754334040102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825393685) (lf 13087522846) (lf 9003074071839315427408) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 139648580960286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 8855355988668131672116) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 1062968269717995608) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905692598437) (lf 1080949679992627228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 117661435084876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1107970729612066824) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106302) (lf 8560226073697495678984) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1105927) (lf 3457325) (lf 9076843001849941131286) (lf 1105927)) (node (lf 4228243495) (lf 1144021519413788718) (lf 4228243495) (lf 4228243495)) (node (lf 122059750981774) (lf 8855256897381701435422) (lf 122059750981774) (lf 122059750981774)) (node (lf 139104127590573) (lf 972862741730230294) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 3260771) (lf 134148203790404) (lf 10671480967)) (node (lf 65424633258007) (lf 1144026468625399884) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272279) (lf 9297969755648862617644) (lf 15101272279) (lf 15101272279)) (node (lf 16443662515) (lf 10402447428) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 13087719478) (lf 221195) (lf 221195)) (node (lf 9224227824150015983770) (lf 105564659515436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 8855355995265201438784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248985321) (lf 1130538761970434152) (lf 17248985321) (lf 17248985321))) (node (node (lf 10847144912192639614982) (lf 878307491057238046) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 6420178592157042720796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 936833944040112140) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 972854491232108556) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 4362461229) (lf 864791188510081078) (lf 4362461229) (lf 4362461229)) (node (lf 16174948553) (lf 9372026940224896368670) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 90170355908644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182836931262867980292) (lf 3178869) (lf 140753058463812) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 1135039060579942512) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 8855401020266358947884) (lf 1810635) (lf 1810635)) (node (lf 16980549875) (lf 138005219033156) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 138550143057966) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005191888) (lf 16844881947) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2056315) (lf 140753864188020) (lf 2056315) (lf 2056315))) (node (node (lf 101716168335525) (lf 98967321337908) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 6715398554930970476572) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 738675560569667598) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326211) (lf 1153012773601722382) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 140747421024276) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 878297596391964716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 9372080982320913285148) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 140754333843470) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 9076734924254977064998) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1008911880586788928) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854691476) (lf 1144014372185554998) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7584211053) (lf 137999849930790) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145171) (lf 3359103) (lf 140753461166150) (lf 118209782145171)) (node (lf 106115288703145) (lf 11275583518) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843421) (lf 8855401021365870575662) (lf 1843421) (lf 1843421)) (node (lf 13798700558169410289718) (lf 1130522267685158992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 417827) (lf 878297595318222876) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 112163071557696) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 936833943771676680) (lf 1892515) (lf 1892515)) (node (lf 9445872513899808129212) (lf 74771488866312) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 972859988790247446) (lf 1409392645)) (node (lf 130304812884133) (lf 878300895061114926) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280989769868) (lf 6715398556030482104350) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507057873101) (lf 1130537656821645332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 8707800052675719594040) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 1144024269602144328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 1080987067146436704) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419347153) (lf 138001057890360) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5973155863) (lf 11543273516) (lf 8707908156658962727000) (lf 5973155863)) (node (lf 1548443) (lf 12215189558) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 7527136373262611120182) (lf 8523603999) (lf 8523603999)) (node (lf 135805189939383) (lf 1130537661385048152) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 1135014318951071772) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 139651667968076) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 698136016963354636) (lf 7852564517) (lf 7852564517)) (node (lf 17249067261) (lf 8707836055084459556872) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 1153022670682914852) (lf 4764803079)) (node (lf 25841409253391) (lf 878307492533633076) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528078) (lf 8855301933377975222302) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368016167084) (lf 1062934734277804054) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 3228009) (lf 1044949469739221060) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1135024764781297750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 7896026213243641315372) (lf 15101272279) (lf 15101272279)) (node (lf 9224480056519836713138) (lf 118753161936923) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 13422362659) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 123156845821996) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 9371909865326282195008) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16443580601) (lf 1099008061853302892) (lf 16443580601) (lf 16443580601))) (node (node (lf 127005338443943) (lf 918841536971112478) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 9297870667660967264284) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 1044920335097200652) (lf 7449927719) (lf 7449927719)) (node (lf 17248952545) (lf 8560226075896518934540) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 110512261111943) (lf 3440961) (lf 1153040262869221412) (lf 110512261111943)) (node (lf 167130062766124) (lf 963870386754863158) (lf 167130062766124) (lf 167130062766124)) (node (lf 132506252353741) (lf 918828893258481708) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 972867689868099620) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 3309941) (lf 972891874627551302) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1144052852273938499) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 7527082325669036064814) (lf 1827019) (lf 1827019)) (node (lf 16980549813) (lf 138002668585030) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579351) (lf 16107462768) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 109963242962996) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 698136016694919176) (lf 942183) (lf 942183)) (node (lf 2089211) (lf 6789068426640514777096) (lf 2089211) (lf 2089211))) (node (node (lf 128105521160359) (lf 109964250382408) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 9297942725255005323292) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621357445551800392) (lf 1130504671069667342) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3514795) (lf 140747018387470) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 6789077440436839301140) (lf 548869)) (node (lf 128105521160329) (lf 117660831776854) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 7527091322972686172188) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 936833944174329870) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812293645844612) (lf 3195205) (lf 91264163282982) (lf 900812293645844612)) (node (lf 3691421747) (lf 1135014320695902262) (lf 3691421747) (lf 3691421747)) (node (lf 1990867) (lf 819754099502661684) (lf 1990867) (lf 1990867)) (node (lf 17114718443) (lf 1130533259848810532) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 3309943) (lf 140751447654470) (lf 1237015)) (node (lf 35737953558581) (lf 95667980976156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 8855256906177794457646) (lf 1728667) (lf 1728667)) (node (lf 139104664461493) (lf 129752774836294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075615) (lf 16913031292) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 138550545711156) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 1130485978969063432) (lf 942147) (lf 942147)) (node (lf 68727329366077) (lf 675614715594063880) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1204363) (lf 3391773) (lf 1153035863748902932) (lf 1204363)) (node (lf 15772016811) (lf 819749694678155308) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 963862689837924382) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 137998641954836) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 3178833) (lf 101159767932984) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 1135014321366990912) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 1008916278968844360) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 1130531060959739942) (lf 7584194665) (lf 7584194665))) (node (node (lf 819742003734659206) (lf 3539327) (lf 9076770976141740277840) (lf 819742003734659206)) (node (lf 516157) (lf 105563719991326) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 9371765743541136310324) (lf 2072797) (lf 2072797)) (node (lf 17114783959) (lf 1130534362313244752) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 878307490923020316) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 139650862661696) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1130531058946473992) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529118) (lf 140746615717896) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 140747555258390) (lf 4630814725)) (node (lf 1062952877763674252) (lf 900827139535339566) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027415695) (lf 7084360459103108497438) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091621) (lf 1130504671606538262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1215997189164187654) (lf 3440993) (lf 1153051259327840312) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 1008918479804039244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101206) (lf 7527055302971760164908) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153054011731837136) (lf 1062950677531951160) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1261038683465875464) (lf 13087653934) (lf 1153052360986968152) (lf 1261038683465875464)) (node (lf 2056383) (lf 15033761888) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 8855355989767643299894) (lf 1827031) (lf 1827031)) (node (lf 16577896633) (lf 1062977065811017832) (lf 16577896633) (lf 16577896633))) (node (node (lf 8412526040113556504708) (lf 107213659291678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 131956428636256) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443613413) (lf 1130493675819008012) (lf 16443613413) (lf 16443613413)) (node (lf 17249067233) (lf 1153051256106614792) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 140748494766116) (lf 4764917767)) (node (lf 131403384938639) (lf 1080962874132160564) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 9298059819944828796958) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1107970730551590934) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3244397) (lf 140751447654468) (lf 14161191059)) (node (lf 101717107859607) (lf 1144031966183538774) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 9371810775139363586092) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798452) (lf 129752774836292) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14832345229) (lf 13690830915) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 100067235512366) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 9372081006510169096264) (lf 15101305049) (lf 15101305049)) (node (lf 15638143161) (lf 1099009161364930670) (lf 15638143161) (lf 15638143161))) (node (node (lf 127005338427527) (lf 1134993975838007326) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 963862689703706652) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1130534357749841932) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 1153040261258608652) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 7674584206371291693076) (lf 548875)) (node (lf 8560118005452542083208) (lf 138549740404771) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127557309112456) (lf 9298023790048298139676) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108474212521) (lf 1130531059349127182) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1006739467) (lf 3342661) (lf 936839987327451174) (lf 1006739467)) (node (lf 16308936883) (lf 900825483422752832) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1080962877890625588) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 1107975678689460260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 3219847) (lf 1108004263508508742) (lf 5838921751)) (node (lf 1405158271937331252) (lf 109961632350236) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 8855301942174068244526) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 134150821412934) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 123158188507292) (lf 734173611149213724) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341879) (lf 112162400469046) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1130494775062216712) (lf 1925349) (lf 1925349)) (node (lf 14020088513050138345532) (lf 7674584199774221926408) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3522845) (lf 7674593214670058078230) (lf 1597587)) (node (lf 3020201997) (lf 918828887084204067) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 6641602572536254922782) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1130517865612050452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 3408215) (lf 140749836943416) (lf 112710479093893)) (node (lf 99517816152213) (lf 918844288233209928) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 1008918477992099916) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363565) (lf 1130534359494672422) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851398) (lf 13087506460) (lf 9076843033735778336848) (lf 963870386419851398)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 7527172400960118521908) (lf 16980353181) (lf 16980353181)) (node (lf 16577650871) (lf 140754334384208) (lf 16577650871) (lf 16577650871))) (node (node (lf 10773348927598900822020) (lf 918820090991370268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 131954818023496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1130534357481406472) (lf 7852597349) (lf 7852597349)) (node (lf 115457101795695841518534718) (lf 1062924286098456584) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 1153035863883120662) (lf 10000375941)) (node (lf 3154468903) (lf 1135002771931029550) (lf 3154468903) (lf 3154468903)) (node (lf 16040681615) (lf 7379517371482252951582) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 137998776188950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480971) (lf 3162467) (lf 118753161953348) (lf 10671480971)) (node (lf 31339772698647) (lf 1135019269370642508) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 7896017206044386557996) (lf 6510288983) (lf 6510288983)) (node (lf 7986913395) (lf 1130537659237564472) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 13087703092) (lf 9076897092324469669996) (lf 237595)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 9298239977124063477814) (lf 1826975) (lf 1826975)) (node (lf 16577798361) (lf 1099005862830047336) (lf 16577798361) (lf 16577798361))) (node (node (lf 10846928735012479320070) (lf 819744752982736926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504451858498) (lf 139654083887216) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 137998105083916) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 7674584201973245181964) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 1098968476817080356) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1144013269854871604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 9371864810638310735902) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291503) (lf 747687708499165220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465171) (lf 3309935) (lf 1108004263508508740) (lf 29139004465171)) (node (lf 135801968418983) (lf 1135030264486920288) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 8855355984270085161004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549875) (lf 134150821412932) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 117659421818926) (lf 12953559213) (lf 12953559213)) (node (lf 15101272273) (lf 9372081008709192351820) (lf 15101272273) (lf 15101272273)) (node (lf 1108019664322756792) (lf 140753461534830) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8486285992611741450374) (lf 107213927809068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 6715389547731715719196) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 140754333827084) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 738668408912248846) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1153022669609173012) (lf 1138821)) (node (lf 3154485291) (lf 139649252352126) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 8855355975473992138780) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638012073) (lf 1130534357884059662) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 3293511) (lf 8560226090190170095654) (lf 11476770955)) (node (lf 1482805) (lf 963875884313002048) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 1008906383364194358) (lf 16443449493) (lf 16443449493)) (node (lf 1974385) (lf 91269867536422) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 3473789) (lf 140753058463814) (lf 84023517546408279781031942)) (node (lf 106115288719529) (lf 131951865233436) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 9371846805035894243374) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 17181139014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 774704902311346204) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 138550679928886) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 137997836648456) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 7674674271766769500168) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 8560117995003019984918) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 1135001672419401772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323595) (lf 8855211861385427648542) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1062934734143586324) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918820095354028164) (lf 3359067) (lf 140749836959800) (lf 918820095354028164)) (node (lf 134702591025301) (lf 1080973874818842696) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1080981569588297814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419363537) (lf 101165472186424) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972877333) (lf 1376419) (lf 9076861048134287851600) (lf 5972877333)) (node (lf 1564861) (lf 11544100908) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 9298077846437966217268) (lf 6510338079) (lf 6510338079)) (node (lf 140204310323415) (lf 1130533263338471512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517145063557) (lf 1080971123422527516) (lf 99517145063557) (lf 99517145063557)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1130538755527983112) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099733975230) (lf 8707800026287440527368) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 9076861016248450646038) (lf 1006706695)) (node (lf 3154436111) (lf 819754099167117364) (lf 3154436111) (lf 3154436111)) (node (lf 130855844003982) (lf 9297978755151535980574) (lf 130855844003982) (lf 130855844003982)) (node (lf 130307497500845) (lf 1130522263792844822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 3309923) (lf 135247849635908) (lf 11745222791)) (node (lf 65424633159703) (lf 1008923977362178134) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 9371756731943835041836) (lf 14564384969) (lf 14564384969)) (node (lf 16577880275) (lf 16844898372) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 12886237248) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 9298077853035035983936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248985305) (lf 140754334580840) (lf 17248985305) (lf 17248985305))) (node (node (lf 88859811120685952352403462) (lf 900806791725080606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 6715326497336932417564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1130517865075179532) (lf 7047274535) (lf 7047274535)) (node (lf 141304224686305) (lf 140746884153356) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 747680011046158471) (lf 3350935) (lf 9002947946860493013028) (lf 747680011046158471)) (node (lf 7583686701) (lf 900827140072210486) (lf 7583686701) (lf 7583686701)) (node (lf 16175079633) (lf 9372080983420424912926) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 137999715696676) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 3195253) (lf 1108015258624950340) (lf 99516339626131)) (node (lf 135801968320663) (lf 1144046255204073539) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 9298122878036193493036) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 17181139012) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 139649654702126) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 138004279394331) (lf 843877) (lf 843877)) (node (lf 1024123) (lf 140754334679156) (lf 1024123) (lf 1024123))) (node (node (lf 92919941079177) (lf 100066833752118) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 7084333436405832597532) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551800420) (lf 747682759824424974) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3350935) (lf 1153022669206519822) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 972858889278636052) (lf 1138823)) (node (lf 11745468587) (lf 810742494416699427) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 774711505488019486) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1130493676355878932) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3391821) (lf 1153035864956862502) (lf 1155085)) (node (lf 31339638464533) (lf 1080969471201927232) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915823764) (lf 900825489865244736) (lf 134154915823764) (lf 134154915823764)) (node (lf 62129856913489) (lf 936839992360697894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 3383707) (lf 140753863868486) (lf 100615985488007)) (node (lf 12953526453) (lf 94568603549726) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 9298122879135705120814) (lf 15101305037) (lf 15101305037)) (node (lf 17114783987) (lf 1044949473161969744) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 878300893853155356) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 117660629778496) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1130517864806744072) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 936823494653018120) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 140747555242006) (lf 2483134469)) (node (lf 130303739076749) (lf 819750800632234030) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 7379481342685233922078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 140754333892628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707908) (lf 3539291) (lf 1153035866164822072) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 963882476215304227) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621101266) (lf 1135039058768003184) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141303419314385) (lf 936849887965347896) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825377289) (lf 13087637548) (lf 9076843038133824847960) (lf 3825377289)) (node (lf 2056381) (lf 12886278208) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 9298023804341949300790) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 1108004265991782488) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125905692565637) (lf 1144003926019784732) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 698139315498287116) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002353) (lf 9076770936559321677832) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543626759) (lf 3309875) (lf 90164651655204) (lf 1543626759)) (node (lf 61026049777679) (lf 900818886352986164) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 9298023791147809767454) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 1130533258909286422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422724115) (lf 3309929) (lf 1062963868517138500) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 1135024762163740739) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 9371765739143089799212) (lf 14564384969) (lf 14564384969)) (node (lf 2007157) (lf 118757658394692) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 131952938975276) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401323098192) (lf 7896125307828606435400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16443449529) (lf 1130537662727225452) (lf 16443449529) (lf 16443449529))) (node (node (lf 100616656707719) (lf 963859941058854942) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 9371657643955939688476) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1130531059214909452) (lf 7986798663) (lf 7986798663)) (node (lf 17248952513) (lf 8707800028486463782924) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 110512261111941) (lf 3506497) (lf 9076861023945032040484) (lf 110512261111941)) (node (lf 1369155863667130412) (lf 1080963977066709046) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1080987069898653896) (lf 963864889532268588) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 1130522264732368932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312389) (lf 3162487) (lf 1044949469739221062) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1144052856904466556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 7896017207143898185774) (lf 2056415) (lf 2056415)) (node (lf 2007269) (lf 118757658394694) (lf 2007269) (lf 2007269))) (node (node (lf 12819095695) (lf 16107044931) (lf 12819095695) (lf 12819095695)) (node (lf 16980091037) (lf 112162266251316) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 1130481580922486792) (lf 843843) (lf 843843)) (node (lf 2056435) (lf 7674512142180183867400) (lf 2056435) (lf 2056435))) (node (node (lf 128104447402121) (lf 112161460944931) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 9371729701549977747484) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551784008) (lf 85221681168398) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3547567) (lf 1153035863346249742) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 7674521155976508391444) (lf 90119)) (node (lf 828755251310133384) (lf 123156577386531) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 9297978754052024352796) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145189) (lf 972862741193359374) (lf 16175145189) (lf 16175145189))) (node (node (lf 109962438189190) (lf 3227973) (lf 936839987327434790) (lf 109962438189190)) (node (lf 92487031301390908245950482) (lf 1144014371850010678) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 864790095776448564) (lf 1728659) (lf 1728659)) (node (lf 140203773485231) (lf 1071946881670430756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080563219) (lf 3342711) (lf 1044953867785797702) (lf 2080563219)) (node (lf 3825655861) (lf 98966515908636) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 9297978763947629002798) (lf 2056395) (lf 2056395)) (node (lf 16980549813) (lf 138004547862598) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075613) (lf 17046986878) (lf 15101075613) (lf 15101075613)) (node (lf 8523358271) (lf 139650057355316) (lf 8523358271) (lf 8523358271)) (node (lf 548899) (lf 738675560167014408) (lf 548899) (lf 548899)) (node (lf 14020088513050675347548) (lf 7674521149379438624776) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335435) (lf 3440925) (lf 1153040261795479572) (lf 1335435)) (node (lf 1417261) (lf 864785690951942188) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1080956280149770270) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 85222083837972) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 3244369) (lf 936849882932084792) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 1144019866924638272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1080973873006903368) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194641) (lf 1062940781927301158) (lf 7584194641) (lf 7584194641))) (node (node (lf 963857191810515078) (lf 131954482479139) (lf 1153040265822011472) (lf 963857191810515078)) (node (lf 499763) (lf 109961766567966) (lf 499763) (lf 499763)) (node (lf 1810589) (lf 7527136372163099492404) (lf 1810589) (lf 1810589)) (node (lf 17114783927) (lf 1130537660848177232) (lf 17114783927) (lf 17114783927))) (node (node (lf 10773132750418740527108) (lf 900805692213452828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 112163608428616) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1062934733338279944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902529086) (lf 936823494653034504) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7969930271034297679894) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 918829986595848227) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845521) (lf 7527082316872943042590) (lf 16040845521) (lf 16040845521)) (node (lf 132507057823949) (lf 85222218039318) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1215997190170861574) (lf 3490145) (lf 1153052358839484472) (lf 1215997190170861574)) (node (lf 1499191) (lf 1080976068271767619) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 7895990184446622285868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731804368) (lf 1130533261190987832) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1261056275651919880) (lf 12080021539) (lf 1153055659521900632) (lf 1261056275651919880)) (node (lf 1466539) (lf 16107503728) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 9298077847537477845046) (lf 17114587351) (lf 17114587351)) (node (lf 17249001705) (lf 1130533264412213352) (lf 17249001705) (lf 17249001705))) (node (node (lf 1368103) (lf 878296495940796446) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 747682759690207244) (lf 15906676901) (lf 15906676901)) (node (lf 17249067201) (lf 1153055654153191432) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 936838887815823396) (lf 4765048839)) (node (lf 855780147877691534) (lf 1080971125033140276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271052884082760) (lf 7896125284738862252062) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574827) (lf 1130538756467507222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 3309933) (lf 1044953867785797700) (lf 12013723795)) (node (lf 135802102669479) (lf 1080987063388209187) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 7527172396562072010796) (lf 778333) (lf 778333)) (node (lf 1675407238955417652) (lf 138004547862596) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 14832607389) (lf 13691805772) (lf 14832607389) (lf 14832607389)) (node (lf 8389107757) (lf 105564793733166) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 9298122895628379537484) (lf 15101305041) (lf 15101305041)) (node (lf 1153056760913527000) (lf 1130537662861443182) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 127005875298439) (lf 1135014319085289502) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 1080956280015552540) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1098963530625744908) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 9076861010750892507148) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 7674593213570546450452) (lf 548883)) (node (lf 1044936279962468488) (lf 138549740724348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845983368) (lf 7527172387765978988572) (lf 127557845983368) (lf 127557845983368)) (node (lf 16175145161) (lf 1062934733740933134) (lf 16175145161) (lf 16175145161))) (node (node (lf 5033271307) (lf 3162439) (lf 972868784883286054) (lf 5033271307)) (node (lf 12282388627) (lf 900827140743299136) (lf 12282388627) (lf 12282388627)) (node (lf 16443449555) (lf 864791195288076342) (lf 16443449555) (lf 16443449555)) (node (lf 16040911023) (lf 140748495478820) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 3375485) (lf 140751984590918) (lf 47830836371475)) (node (lf 106115288719541) (lf 112160655638556) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 9298023799943902789678) (lf 6510321741) (lf 6510321741)) (node (lf 65428660084791) (lf 138005084799046) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 123158188507292) (lf 711654507528044572) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 117659958689846) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 828747552714588168) (lf 1990885) (lf 1990885)) (node (lf 114852565098911132447113276) (lf 1153011673687425032) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 828744799506333718) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 918828892922937388) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 6715389548831227346974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 972862741596012564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 3424599) (lf 936849882932101176) (lf 112711552835717)) (node (lf 134702322573461) (lf 963880277192015939) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 1080976072030158924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107217) (lf 1130537658029604902) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 1153049061915164752) (lf 7896026205551422750854)) (node (lf 516123) (lf 131951999451166) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 9371846808334429126708) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 1044953871208480856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413531813) (lf 918841536836894748) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 138551887888456) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 1098963530357309448) (lf 7047258181) (lf 7047258181)) (node (lf 141304358953199) (lf 140746615734280) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 8560262110191096102934) (lf 11074117765)) (node (lf 3154468879) (lf 1135014320159031342) (lf 3154468879) (lf 3154468879)) (node (lf 16040845455) (lf 7527091324072197799966) (lf 16040845455) (lf 16040845455)) (node (lf 132507057627309) (lf 936833944711200790) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 3195235) (lf 127550328717380) (lf 11745222795)) (node (lf 65424767508519) (lf 1144026466477916236) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 8264952087519248678956) (lf 5973401673) (lf 5973401673)) (node (lf 7986896979) (lf 140749837656120) (lf 7986896979) (lf 7986896979))) (node (node (lf 253979) (lf 12215148598) (lf 1153055660864077932) (lf 253979)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 9372080996614564446262) (lf 17114587295) (lf 17114587295)) (node (lf 16577798329) (lf 1130537662458789992) (lf 16577798329) (lf 16577798329))) (node (node (lf 10847144912193109418018) (lf 878301993499017246) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027664485213765386246) (lf 139654889193596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 85221546967052) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 8707691942095406694412) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 140748494782500) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1144021519816441908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948557) (lf 9371909846634584522782) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 828752501791981604) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3557007381) (lf 3342703) (lf 140751984590916) (lf 3557007381)) (node (lf 135801968418967) (lf 1135039055815114787) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 9298077842039919706156) (lf 1827037) (lf 1827037)) (node (lf 2007283) (lf 138005084799044) (lf 2007283) (lf 2007283))) (node (node (lf 10551816850382935736334) (lf 14362894422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 123156980039726) (lf 12953559197) (lf 12953559197)) (node (lf 17248821465) (lf 9298239994716249522262) (lf 17248821465) (lf 17248821465)) (node (lf 1153056760108089528) (lf 140754334629998) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8486322021408760414342) (lf 95668786282531) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 7527046286976412385308) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996326) (lf 698140415144149006) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3293443) (lf 7674584203072756809742) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 936830091722784788) (lf 1204357)) (node (lf 3154468875) (lf 139651064332414) (lf 3154468875) (lf 3154468875)) (node (lf 1679563) (lf 9298077833243826683932) (lf 1679563) (lf 1679563)) (node (lf 8855486620552901755048) (lf 1098963530759962638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3342663) (lf 8707800042780114944038) (lf 11476787339)) (node (lf 31339638579221) (lf 963875879145463872) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184308434) (lf 1080963977402253366) (lf 134155184308434) (lf 134155184308434)) (node (lf 62129856946281) (lf 137999849914406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 3506557) (lf 1108015258624950342) (lf 100615985488019)) (node (lf 12953526455) (lf 138548935098396) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 9298077843139431333934) (lf 6241755165) (lf 6241755165)) (node (lf 13798732086116386390102) (lf 17181925446) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 319523) (lf 878296495806578716) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 139650191573046) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 85221278531592) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131196) (lf 7969822176946659196936) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 9076626829067826954262) (lf 2483101701)) (node (lf 95119232770189) (lf 1135014320024813612) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9297933719155262193694) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016382146554406048989228) (lf 1130533258775068692) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 3391835) (lf 7969930289725995352120) (lf 918828891447050372)) (node (lf 103915996881045) (lf 1135017065582231619) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1135024765116842070) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347177) (lf 138001057873976) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825393673) (lf 1597608) (lf 1153051260938453072) (lf 3825393673)) (node (lf 1548467) (lf 11678318638) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9371864822732938641460) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323383) (lf 1071975468972752984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229469349) (lf 1134996726765027356) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 131955086458956) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 140747891343368) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099197104318) (lf 1153035862943596552) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 7674593222366639472676) (lf 1543577607)) (node (lf 7449468967) (lf 864790095440904244) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065159822) (lf 9371765731446508404766) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127393965) (lf 1044920335768289302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745353871) (lf 3178857) (lf 17180442692) (lf 11745353871)) (node (lf 93694038668630720082395158) (lf 1080981565829988419) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777879) (lf 7379517379178834346028) (lf 1777879) (lf 1777879)) (node (lf 16577880243) (lf 114359611818052) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 12885450816) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 112161729380396) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 9371864829330008408128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248985273) (lf 1071986464089030764) (lf 17248985273) (lf 17248985273))) (node (node (lf 100617059377319) (lf 900827138461597726) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7084261378811794538524) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 972862741059141644) (lf 7986864231) (lf 7986864231)) (node (lf 141304224686273) (lf 140746884169740) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1122313) (lf 3375425) (lf 9076734923155465437220) (lf 1122313)) (node (lf 7583834159) (lf 918834384642424867) (lf 7583834159) (lf 7583834159)) (node (lf 123709085556937) (lf 810742502201393196) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090799) (lf 90170355925028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 3228021) (lf 140753326932036) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1144046259834699888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 9298239971626505338924) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 17181925444) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546511) (lf 15033983072) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 698134917183275016) (lf 942181) (lf 942181)) (node (lf 1040507) (lf 140754334695542) (lf 1040507) (lf 1040507))) (node (node (lf 128104447402149) (lf 109962437656611) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 7379481341585722294300) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1130494775464869902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3416479) (lf 1044913185855406094) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 140747421040660) (lf 1204359)) (node (lf 11611234443) (lf 810742495423397932) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 783718704742776862) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 747682760227078164) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888523) (lf 3457357) (lf 1153040263003439142) (lf 24740957888523)) (node (lf 64325255864357) (lf 1080971125838446656) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184259220) (lf 1080969474960392256) (lf 134155184259220) (lf 134155184259220)) (node (lf 7584211049) (lf 1130517866820010022) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532423) (lf 3408255) (lf 8560262142076933308496) (lf 118208171532423)) (node (lf 12416622761) (lf 95668115193886) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 9298239972726016966702) (lf 16980386013) (lf 16980386013)) (node (lf 16577880279) (lf 1130531063778312272) (lf 16577880279) (lf 16577880279))) (node (node (lf 1368227) (lf 878301993364799516) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 123158187999296) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 972862740790706184) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 972852292208853000) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 936831191234428950) (lf 4630618117)) (node (lf 846771849111306380) (lf 864786790463569966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 7895990176750040891422) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 738675561106538518) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3318163) (lf 9076770962947600744504) (lf 1171471)) (node (lf 9002857885867424759956) (lf 963882476215304259) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962176150) (lf 1144046258022760560) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445818464107210014928) (lf 1130517868027969592) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972860937) (lf 11677319203) (lf 1153049062452035672) (lf 5972860937)) (node (lf 1564851) (lf 13423149128) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 7527172402059630149686) (lf 1843423) (lf 1843423)) (node (lf 17249001717) (lf 1130538760896692312) (lf 17249001717) (lf 17249001717))) (node (node (lf 8412526040113757855906) (lf 1144000075715338268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130484879725854732) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002337) (lf 1153040260990173192) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 936838887815807012) (lf 2617368583)) (node (lf 96218744414351) (lf 900827139937992756) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 7527172388865490616350) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 1071941933532561430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5570207763) (lf 3342697) (lf 1071971067906097220) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1135024766928781398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 7379562415175108132908) (lf 15101272265) (lf 15101272265)) (node (lf 68727329415221) (lf 138003205521476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164998020038606868) (lf 13423370312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 138550008840236) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 9298077857433082495048) (lf 15101321433) (lf 15101321433)) (node (lf 17248887001) (lf 1108015261108060268) (lf 17248887001) (lf 17248887001))) (node (node (lf 127005875314855) (lf 963857187447791646) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 819747501627588636) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1062934733606715404) (lf 7986798631) (lf 7986798631)) (node (lf 17248821441) (lf 8781587004781436207116) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92368171745412) (lf 3522881) (lf 1153051257985663012) (lf 92368171745412)) (node (lf 167133283991596) (lf 1080971125167358006) (lf 167133283991596) (lf 167133283991596)) (node (lf 1728595) (lf 1080958479844114476) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1044925283906158628) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147990677) (lf 3211639) (lf 1062963868517138502) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 86871887822876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 7379517380278345973806) (lf 1826971) (lf 1826971)) (node (lf 16443547829) (lf 138003205521478) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 16107724912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 698139315229851656) (lf 843811) (lf 843811)) (node (lf 2056427) (lf 7969660047360073564168) (lf 2056427) (lf 2056427))) (node (node (lf 101716168319113) (lf 112161461657676) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 7084360458003596869660) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 137998239301646) (lf 16175145191) (lf 16175145191)) (node (lf 3383707) (lf 1153040261392826382) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p41536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ba97ac4a3058e04aa979c5e124c14bc69759058a5df0edc976c03907914b5696a9076a5d71d8483c52e9904a20c2925d24b11094b9e01c92baa5cb065c2ef82d503a54b8e0cb85e103a547fe2f391fea5c30f2482f52df8072417a96ec25503a14b6e43a889724b54b660a19058a5af0ee42ee84a507a54b563a39078a5a74b042f948df91be213a968c13f20194b3e08683d2a563243495852cd826e40aa965c8bf10994b262ce8692a58f16ac2fc52c5a57e17e2961c5f92583496495fd23511ad4af612b81d0a5770edc2dc83c8a573202495bc875112e4962262c14320e10f3e1dc83ce8987130c27c84c4a56b120c26052b3876e243401c92b1910a0f22957c04d02c649aa94dc2d52535237e43a88df0be93f3601b80331f994ab62ee84ad07a54aae45f880685ff01ac04242fd85fa0cfc17f5279808e49e2954c05d011a0042914c19524514a6e0cb929aa54f04ac00b8080a54b065c12a81d101824a8e42492a19202205a94fc0170026049294ec013024d4a6e2ea806303a54a661029297880e021a162c7250e4e04a2160c2c5066e0b0294ac14f0eee14cc1c987a922b605ca949c545097946d62a5867f0f6104b61d291b4825304b400f8128a3f31c9c8fc4663882e114a32fc0e102051636331858d0cbd4a4623b851d0881214e4788852a51f1164228809901b14a362e985f8a517223c92d5289812602ca943c39d05ed4a160708126a507162c2c68692a247448c88f869722414a0643a88dea4ff174c2ea908c8357065401e8233035549f607f82bea4f7024c06c5279812602da93bc19f03e317b40f85275872e46ea939c92510e70ccc4408872a4e3152425e526f85b649b649088679212219a935c093016949a60ad81550169499e24286da91eb243447a52658342087c01752638f5e1a4a930c05b2489497e16781d2a4bb00842d3525b8bc249661dc83d0a4af0ee403383d2a4ab20fc47cc8eb11f1494e1448352a4a30cec1a6823ea49f067c2f585a6a49b21fc400483b80f220ec925c90d1005236e46d885992022162924c5f703a2491e43f88d690ab242c42a48a5a46a2292922c3b907a2490e03c888f12162002920c3fd07c6366291fc21d04cd38ee766829d1c75244634880d908a51fde48887f7247b230c2ab523b86b60eb291cc5110f0d0f1e1db83c6a46f0ee41e652359216223a919c4f70a1210ea918c2cf192148be0ca81aa8f131dd43c4522d80d602023c3c7750f0d48ae1db85af07de0f1a914c29d0b6201040d652278b5e0fcc2fc4097843a025c06c52258e0e1e6205ec54f074e1eda05cc0b9002a02f2911c523087548860a7838b021205ca90fc39b0ef61c743e387b48de71bcc2d3521d86ce18d43c6521b918e232443e479b8ef60e6c2a087cd0f6a17a41b8851f0f36186c90652178a82485a90cc7790a4a1be43ce52178ef61f3490ac39b0f6d484e25892118ff220ca907c5290f3548363bc87990f361b442e285a68113067402585c9056607fc0e140878112004c043520b80d6021a3f5c0110fd61fa2904c77b0e3a1ed427c86daa40f15643d5920592362302410c9091041480e1d287b8a403170c0fb8616a3ff067c17281fb03dd47f634f85cf0bf547ee2d881aaa3f30e843d9425f812e097c06c51f786de062a8fac1910a4206228ebc00b0002475a8f9c29106a547c6291843ca3df1c043b651ed85120be28f5c17701b2009409351e98fba06428f3c90b11ad474e0aa91d2a3cb038409547b98ef61ee2435c8eb10d5478e241850aa3c3148c28548fb843a08fa474c90b11d11fc63f888fa9c273854709850aa3bf476446c51dd917e222a8edc177024a009406c51d9921a20ea421c0e306a51fd63fa88428137056c04d51d78b5e17e48ead19f0791474e285833d02d547060d8802e905f470441751d18cca09b23ffc82f0ffe23042ac51cf8b8e19728e6c77b03e217ac2f687b8a39717b40f751c9833e07c28e3c0e7024947160708124a387035c13651c1923a23028dfc0fd01ee00ba8dec0d72377087413651b98a4612628dbc8b10ab146d63bd854b0d221eda8d9c51d08ee10ea8d8c887101f240440748e5920223928d7c7790f3546b64868884a357239448088869157247445551a9904a230a458d161118522be46488b08ff31fe445751a7911622fc42051a586da46328d1c615082546864308909104d1ece3bd87b2a33f221448688d8a33b09dc5b4519b8c36196a8ccc21d04d1465e10e8655036609028cac7fb122d464e04e86252319040608084a0a2ef0d948bb51919236243a8c7c1a103460d4a8c6c21d0489462e8b78baca3130ce413451878ef20dec32b879ca2cf1dd48b35169870245a28c2d16d0759460e43c8825922620928c0c1af22ff0dcc11f485f9226217a8bec3bf0782142a8bdc2ab22e545e607586dd093545de28c862d0f1945d61449173843a0dcc1a95171829a14640af516f84f22d528b6d16110f145ae3ff88ab096145a614282daa2cf14643c548cd907221fe48588448ffb1ff443f47e78fce23342c4516581c200ba8b1c483093545864898910a2bf21dc8aec91d105d456e4918835919220d248dc91d123545661b98240a2af162446b890b119920ae48d891d10ed1fee3fd882aa2ab0534289835b02bd15760a78535070a05ca2adc55d09ce156a8a9c41d08a1) (q (ReplayFast.packedGroup 6 0x247443147ed91d61fb245ac8eb1205229e48088a68437243410d480d921a203220ac90b08291f9648587e48b1323542c448a991a6162244cc8d10b1113b645e84ec90e322e4276486f916a13b242ec8bb09d9216e45b84ec890322a4240441591321052199c871066521464378332850f217414347ed90b60a1a10dc851043500463f680108fcb1f9400847ef8fde0042905c0612615480e03392e285e70fa417952018efa499a0d5c5b7035546d63bd91b4a3ff019c92d51cb8ef2483a8c3c77b2429459e2f3920084bf01c412f40e982b203a236dc77d0db51ec63bd87b08f6b1dec3da47b78ef61eda0f6c19f03d907ae0cf81ea82d705540b541c5833a07120e1c19d038506fe0ce81be838306740e041e9833e07a2311c77f0c451e663bc87988f2f1de43cb47958ef21e52149c1a3052505fe0ab817e8f3b1de43ce506786d2459a82fc0732395415e2a59202a05701cc8ff40bd8ef602f2806c529230d3fbe1a3834105f1116682f83d720ce11647f784a3201a0f327f7d06726a201847f78f8d205601ac82b817726ce01fa82bd06726a2019c82b80611fde3e34815806b02ee47ac0eb8128a0bf482c251906708b24d6482f83cd8ba60ee496283cca6cb120c25e520b9f1a40ac9b2920aa6cf005c0935365a056419c9a8806720ae3e3403592a703ae3e34815906726a201847f7806b23d54d8e4098882a6c31b34374534b87e64d2a9afc6f90fc50926368873c83a717540cb934703a5090e1218339049140ae9a8902b00ca419a9aec08d01894d6e02183c8a6a707e404352cf8c3619628f3c16d0321223e2e9935323ce4a32422c1970ba60ee494688d71216211444792cf03a545d61ce9174a6a3419c22c905f08b24d649a8505f87ba417a9a8d35120cd4d668068458a6af01b40fc92f6909f21d44275355874606429a9c1970772211444781d325ea0f4a9a8c5d325854d3e20b843ca69b01a40405249832e095c34f9248a2a7186c8a9534b80864ac49135349a4be4d1e92385f8a397067c17a91caa68b4afc2fb534185a212b46a0533b8a9a4c8620b8450a5ef067c97b43c9876e16bc1e452d987724b62976c41d0cb14ac646c83b70b5e4ac2968c3b70b5e4bb283bc19703a541d60cb85d526410f461dc82c725c6213c43a83d0a01b16bc82f43d1912e0f420f8c073033e0bd40f84fcd8ba649627c6cf8d201a41dc251906708b20ffc1dc85d300b60f4c44a888f117e242c46e880126863f3483a52bd819e00ba83bc4591f1a403426485f120ce104495e92d1041611641ff8ca3094a41dc253902b05d2132409484cd194a05ec3a593078a3615ca968d2d1027240ac03982e523c94b6625383d2a57b3e3496c900ca0e3065c95e50598b5e173c34f85f6a01b41c47c6845920ce0fac806875d20ea4d049a1500d9f1a416409e90711f1a419c806805b08b20fac983905f26764a329a1c5ad25194d0602d845907d64cfe2e992c0a5ef17b497b533d8c3a142a99dc039100f237445f880700f147561db803923a94cde8cf928ca503202494085f6a40f4a0440452038d22480a83cc5230935241602c8904a0e714cc90348e387520622250c90d11c511668339073266e128222ac45509f61162839d07920e54ce62dc86e8a66f41c41ed905e9027242c4095335846216d42169316a663215413f52eb87ae0202970c049010923be337884f10ea23ba96fc08b01894b760bb812690db152c8be44c5923a21b419944418a461102250d07309424bac26252cd832e4b72945c53f0ae51316833805320b21314035806d20564cc482b902b0e9a4c4483b44c5a0b2419c7c6928b0989207643a881ca517416402992cd00e6415c96f83b9027a4034945890b11064b82999c5bf0c361aac32e52e1a60e4b82997c2cd25c54bc60248080920b177c92f86cd0e36241442752d58e5a0bf2250d2f11f1a41cc975905925aa1854997449d893a13c425052d5a0ce4164999933520ae4164999907125aa4c6e033931aa66b41c40fe808500920504806533387721d343ac907720ea1b34999808503fa415c96dc06725b6497a999c0310092417c80685b905420f243f886e8a66304ec83852a98e5a130a3f9c7f31125205e10280868fe7240440b80c08fd3178403381970772023412a92a90fe61fbc3f48875117e243444b884d102a0f4c0ea811301814cbe203907102824034996c04900fd4cae92c9329818a4c9e9508892a5fb140427d84bc910b2214486806725f94c96023807e90ab215442252b78bc2019c95b5323808e0202990c2cd03a54c7e28084bc911715e42bb8575095a4ab4168889511161c6a983c495260e417a98ec31b03114c6e96b92cb24bd4c6620b8456a4bf065c92f53178c3218da98ac16301694c4e0b18188a6230ee416a92ad25c64b2e9658894a61f151428552dba5b6213a986c3b707914b369669058a617176492c530982c6013405a52b7a56e213a983c5b920e94c1602d9258a6071c742d342f380b64b5a176c2ed05e60d4a980c57524c13f3603c8143027204fc0188fcd20b240ac8068163056a197a978d2f120e5241643a8906919f24344678588911722fc48241ef833e07ba3f8c7f111154bfe38d88f311fb242c47e52f1a0f241c40a192f0a0f31d7c83c52fd9122496a97dc19700b2497e2ef925ea5f3186c32e52f785ce) (ReplayFast.packedGroup 6 0xa749f5807ea5eb4e6441c52df80d64b7c423889100fe07f485080670bc2480c97a83d2a7bf41f42e983e70b6217e446c92dfa35a4f5c87a51dba22e031c8a091db2292012c9d192df03ea428296fc3e700d6019c96f902901c2223c9cbc5af21e94b7e2e9934b21e9476e02580c704064e8a3f9c04b2745041e1f9890c818f445c82a87f3200201740838fe7008e450425384c3018e476c850806d26ea020c8a481f50ba60f9c83e83d30b624e5a8edc05d0bc2476c25383d307b643d2063c3d720aa129c800805d018e45242e983d3112a237491390f4818f0f5c82a84a72002017420283cf1126225c22a92a1109e178c06390a103fa01b422a81ed265a092c96f40c780ba09542f080c68fe7041c7f3804700d201fc82a91410fe641f49f283d727be42840fe91490b62445c03284a70ba64e5c1e953df87ae445c03187f320fa17849ef9399040a235c8a485b1121217dc8a586a927db112c89a53e5820e3f9c0349322a4e7129c1f083d28fe707fc9ef4107a0aa450408390010fe649ca9c1c04b010149ce03493e4921b16f491791a726191fce88b914120aa1fcc25384c316851fce8a083d720aa4fb4850813b218607fc102907d229200f4116819510724e6488b4107a0aa4504046938307ae041c0b692730fe64cb448690a127db07e49ef490d921a178488b47f380ba01b488b90a1094e178412a87f307a549ce9399054a70f179c2e187e983de07b40e191750381041e9c183d720aa450488b84c3094e04ec59590c3026a041c81493870fd2428403681f926594e1e01f90f4a70702fc04e9141270e130c043905527d204ec26790c316560c640849382a7d32ea40858b26a70f021c82a914109864fa409d93870632430a9f4d3e927694fae10290c2a7d30cd41a083a3073209142678b59173a4f9e1398b6ca7cb02040249273826a40a23d3d2730f4d4f8e2018086a7c347640d653df8276430a9eec88526194f6e025807ea7b301142d885f711b246b48ec83c7245e108c1139278a7af011498653d58bc2019c12b91cca7a7193c36153d18b5e4cdc6a053cfa6d2105c2778450a79b09949e5c5eb239145de1329176a79300bc08b80d8a66b4cd46a053c7873e0bea246c73d091a1b5c07452d980ca4b629e2c4291a82221c45386a908cd4c9e99383cea6e302342ee932aa5bf01841e7896f1126487495092df26e14f0e1ca83b2a783155c42d88c2a6c702342149362a6530184905825926514efe2f681eca77b08942d353bb89f2140422b51e78752479a98ac417083e4c529dcc4ff0a12114a9dbc5950cb14ed62a6817ea767350421485fca763467c2f9539b8d524e6c45253af820e1faa9d6c551032146c62da808d007e08c405191b1078d4eae213922a8bfb17f423353a9882e10e29d3c3a106a5031e063810903a94e962a8818aa74701ac03f53a1904a45529cfc15d03250b8e171812aa0eb018c83a42b5856a125a9cec86f10454d1692c869d26894e6e46b9399a46a47fa962c5d324b216bc9625397a46a235c9465395882e488a9b1c0c526c60f129c9d1ad07954e4607c80e8a4cf16b42fc4d41807e499a630cc4d18c204246a04c4d821a042c626538fa33e0f0a9c6d07725960f4a9c5c81501894e262d78908a70f2ea40868b8aa70b15341cf817e80230044062538382162e3a8fdc25523f54e061048086a6ff042c1ea537d80864aea9bdc2cd254d4de65c5811317514dde14580e8a6eb07f49b9c06d01054dc60cf85eb03de00bc9b7c28f01d14db62ba83c680234a84008536b8932140421d5369882e10ea2fec8a7110d17ee2fe85750bf54d9e46b85f2a6b7153c0bf441b8836026a9acce771cf2142a9a8c429078d4d262a68662a687118c6535335a33e2292997c8a50b5e010c988c8d9261746b498652e380be0954956c5d503a122962d785f688d3174c3549259114a11a2951c05f04aa074495180c6a54f47fc9659202a54b095404685e123f5499e214922aa4b71dc4368876ea49301848f551cda39a47fa912c60b0e9a1d6436d85a6a43b13e42808452a42f247c90ad161116d483e163873ca3f7031495181d0a3d747fc2f091db84aa473644b884f03a145de2f581eca2d345a483483d920c145a61f683e120b9244e2778912923b14fc331491389e6114a486c05f2549242e03792a69213175492449058baa4d22445c0651115240e03791da920301bc8f548f1833e4732475c3e726852356167890491a71a6c99a48d180b24b32464c0672621231e1dc92ac917f019c9974195832a47ea45ec775243922ee3bc92248f371e6c90b41018a4604020afc14d02bd05be0a7816e82eb053c0ba478f8eea1e3a0d4c1950351069e0ca81a6835b06540d64161829a05821e1c3b707850f161db83c487970edc1e548b9860a45a20b9c14f02e505c60a7817083ab065c0ea41cd832e07321e9c3b907a507460cb81d0839f065c0e747a78eee1e9a3d6c7770f591ea63bb87a88f4b1ddc3d248b78eea45da3c5c7750f150f561dc83d48f1b1dd43c647ab8eee1eaa440c3f326b520de4408836905b2204416485d91922172450c8c9118d21d646488a0901321d44044481917e12023f7c8bf0fdd225645f8894903322fc40c4811917e204244fc8f1113d2186484886090b7244c42d48519226214244ec913113921be48e886e90c7))) (q (ReplayFast.packedGroup 6 0x7ec83e90c327e200dc91781ad1fce089c14e80932052013487a83c7084602ec0b4917d0a16039401752b78bc207428a4c0631f86507c8a49116a48b038c149514980c63f0ca0c80631f8645241f585d32572506a8bbc0712799453601b883b28650f461e89116a0ab1784a0b43d187a241f48a5890b228242842f092c300c63f0c01b8059248922162a087b487a3452c0318fc307a20f5c88b83eb07ca452489a85e30b862116359861687a3445c44280631f862114814803507a245248a5890b2282428487a875b27ba4532442c0631f862114a119028908b0f448a4914b22ee242c8a090a100a2503ca0880e10bc2018c7e18059121605dc96e91c509460b1c9c643d1a296242c8a090a10bc2018c7e1805907a24d1c82a884524060744163824b120521168a5890b22824adc85043d19216211482a942920524fec82a914b1216450485085e100c63f0c02c888503860f4494f488580c63f0c01a8885287150a68bb80631f86452c48591412142016402880e1038616a4447484580c63f0c8a5890b2282428402c813120520144422517780c63f0c8a5890b2282428402c801300de445c82a917722920fac9a38845838616a44225411a296242c8a090a120aa4dec8615177921601bc82a80130b864d1c0e1514180e245da800c5d5244d242e96180631f86400402a90f5007201e440092351216450485053f7806a0fd498652a5809e07020d3c29d034d45068ff91169217018c7e1943522924504861902b20aa242ca1a91492282430c9cb907d254a43d29cbc051281d4a96a1a91492282430c3ad914d0b7650440318fc320020154961942ea283018c7e1939720fa00dc8008055254a200c8ec93eb229a050c09e93f722814ffe2de93d6a72f018c7e1943522923d847af81f728524e5c02893fea853018ca148fc2a87b07dc0e146d38da60a4aa1cc5a9287150ee03982e503dd50e698690f4a86f01442e482b9038550d688b90f50ba6018c7e183eb282950ce2d893f0a86316bca17c079285b4c2c401542b8ba60fac01b85b1283950a609b9054a84f16c42e7869f25d64fc2a12c03300aa01e2a11c13d218550860318fc3283f016c88b541da50201e28a8c079100647649f8514ba2a245240318fc322960fac88b541b80c601e47e153fb80c63f0c09893faa297452c88b42b18562040a8a5c0631f86452ca0cc03921e9452e0318fc3229645448a485cf24c14d162e79344a82f00dc930541580724982a09c43310e3227c438538783ee4e1a838c5db20e14a260b19288a5874b0c88b541180c63f0c0188037006a41f4814940f8402170ca06c2b103854fae14f93eaa54b018c7e18079254a445aa05c5bd078d4fae2dd81aca2a345449f5540987be49628a8c0631f86050c8a890c2a6a316f49a854078bb250160199260a7d74fac8a054038832188aa00c28905f54f762dc93dca7ff04f481453fb82ee41529f6c24b01b14f6603c924d03a10f168d683c4a7a3225492c539780e64e1a9a3c0631f8604dc09890c3056240a28a8c76122a14b0e0318fc3254b0f7c87a490b826240a2063c06d2649018e88b8063008e031c96190c31216174c2f091492142101c10293729217031c96190c312164a648a4490b92160f7487a490ba72e242c03690a100d240049a392e29217018c0238081272e031c1eb8403226a43d49e293d927f6235a031d2a52586430c0fc90a1121641540318205229217540ff907d1fce00f41168195107221fc966900103a2095c8a591d911b24e5c88b93ed278b1aa41f185f6a54b031c95293e322694a967f380c7254a4f1404283d7080e445c87a93d122914f167f3804b21ea41f4121822d27fd4a96029806d00d2445c85092a52001242e7f380c721ea242c1eb8403080e44d49e2914892173f9c4858086a7ff1174214844118f5242e96190c303fe08140fc907d229242842d885d527e220e48ec887f11b24b8c800890b226a1aa42fb83e3222d242e06384031216445a9d8d3b1078d4ff62019322a7f74e6485053d987de1aa499a8fe7008e229446b923500da4f6492c53f1807a08b491752c3a5864fc48a453f980860a740d653ef880e012c10182fe9217019c03580810062012c023907d1fce08b4917883910fe48d490182c71216128c1ea53e180c60b3483b52c3a22e43d49f090a100ce17542d783dd25854f86063806d27e245249f083d70806445c89a90f50ba61aa49e88fe7008e4b149ecc06120024f6403f81f520f94f8606393e103ea41f49f7829f053a45349fbc49520514fd61ee806525894fbe9f8914927de01b404053f38af61ba29f0d3e100da4b8481493f305420a748a6907d009617240e153f380da4fc48a4808527df012c87a93ef20f94fc606393eb8ebe45429f0c0c727c24fac3ac9148a7d743d414a806d27de4fac83e53ef8b5e477c88b53e1852a01b4181914d27de41f416085bb265a07f48a493e125e1477e02283dd035a477c94653e187ae445c87a928d008a4f8446c53ef80da4fae02581f500fd4f9613f88db0bf54f7e1b9918ca61f170c0e052eba3b223642fb52df89064c3a8edc88d0fea06b2063d141222e476c83e80c70062011c87a8fe707b608b448640c7818e01ac9759141018e445c8ed907d25be16f487a52dfa7be452483e806b25be43d4070804520524c3444687f5035a) (q (ReplayFast.packedGroup 6 0x292411892071b26388ca658e9504ae176c02c827f10aa0742a65c1f3027a3ad2903c42d0b6a234c4738a4ba3ba0f2a524c69b0c32012c6bb88ef1b8e07dc6ed85cf298d23be12b85db00b223bc0e84a1b86760d3412281590686056c50d94e1033a0694a6e802f29c6292411894cd1bc6372c6e78dc7299609a434d82571bb6292c10186131aee0f7c5224a4989ee142421f834d02aa0d0c6ef8f571dca3c1490382691d4e095c52480a11335481e2ec803f03ea07dc6d38f4507be016c03c869f240e2292a71c33b069a0914a70815b02b2067449e802ea9c3286c19d834d048a05641a1815b29c209a40cf802f299224f2a70ca2f299f142427f845aa993533ca648ddea99f08b41188e82a7a34f4412c82551d554f4628484ff09ee14146fa82571c2528be0ad815701b1286e19d834d048a14241a184f7299e4f44a70826729c6537421f8a1b1b8e36ec6e58dcf00be47ac1ee83df1bb6080c6bb4a1b846228bc50d54e386860cec1a68245299e538413393d10a1213dca718231143610fc517ca2f085a539674a82551bf9538e6e38dbb1b8609541178a1aa9bb05640ad94dca9c34f4419d834d048a142427b844b087a112ca70823129c553862258dd30d4e53846e1822f29c7536451754e1889605640ad8157033a00bca6c8ac90d060362a6fd24d00f153760e0819d0b2200baa6dc385075928be0ac815b145e28c401754d9a9b210ac2138dcaa9b3374c2168ed6a7a30cec1a6824502b2056c9e8802f1bbe067474194d7845a24e2a6acf050bc2019ca6a53d186760d3412294cf1d4e377c28484f7087e3b94782803f0bc2019c9e88e83045a16f4518922f085220e4790887f29ab4b342258e0ea7a33a9c78285e11dca00fc2c881c127a23d141018da727db0f7c93053d19d4e3c1403385e11dca0f749e880670bc2056c0ab884d25c607449f68e0ea99f05640ad819f005e1644a678ddf1dca3c1401f94d11d0607040fa81f71b4e3d141fb94d38ba64982a68c22d1279533e27b8509087e533411785b71462533c6e58dcf008a53446ed86a50ba60f749758194a9a313dc284843f045e28c4a678dcb084e374c19d86b3146618aca688deaa99f08bc19d84f7085a10ac76b94cf1dc21acc519862b1dea534651b87530f39533e11786a514661ad477a54cd8b225334118893ca99b372c6e78dc30b6a07040fa81f71aee376c01c83f70d4a174c98885f6a997378c6ef85ab1b8e372c6e7806707ba242250dc15902b6286c50c802ea99308bc6e1530582b605646e585cf033e531c01785911b9e07041ee81f5260a35daa63cdcb009601446bb8dbd07ee4cbaa62c52511770ddc45d54c3856606fa323c0a102c118ee31d86470b4d53061e084bea97f171424b54bd8a2246143c654598f9e5162a5dc5490e5a048426054b98f9e0df4296948f235e1bb4a5154b790ce21eaa5ac77f0c42142aa59c1a1033e099aa58c513226952be08c811f005d52b62998777029a144c42d54ab8906135424c54a98572522aa53c22304d952961df8438a947191431c85a6a9431bd438285a69ab714c42998d5aa93f192c21f549d8a5a192c23793a8905f20bc2ad549b815a05aa27dc50109f61302a4cc175292f20bc2ab5495923645741c9946d02ea199405f845aa927120c2a284d5252612fc94ac709020a4a5298cc46f26313ece86d8fb307be43f297cc6af25f1524629387d10df2523aa20c7752881523e1be8798a91b14b4a2c548b8b920712a44c54508b5521e348826aa90b0e94137c7250a8e1ed2135c26f068209aaa41c7c30e4a46d2a40c72520ad22f6287914b117951fe3258438a8fb075c17e54758f921a04a3a5441a8821e32a3dc1d728f33fbc13454778a821f14a3ac3a50f6d519e28f9466a8e7122c074547186e246baa37c66928db0e4c29d87aaa8d7107c04d54698b8e07029eec0eb27b9519e3ec91aea593165c96454658a2a1e32a31c6d72489518605f91d0a8bf1c9c3da545d8eee1dd46b2545b83ae09a2a2cc37d235d515e28a88bca8ab184410854538fa222eaa28c6650f55513e0f092868fdf1fbc2c4544d8c9218f42d3544b870e1ea2a24c61b0b8a196244fc89f0961508628f837b0a821efc1d091af0f6a1edc32094208fab0dec3ea54478cd21eaaa22c289057d510e37c9434a883217448b543f83ba0bdaa1cc49b0a0210f2a1ac37b0fa2147c3cc487590ea10ba936c2db24da1ea2a14c86710651f5628f87d4a84717ac0f554218bd24832a0fc91b0f55506e1479165890e03a23eac7d522c9506611f94178b8e070aa08c7910481503e0d782bca7f7120c25f53dd8dba0afa9c6c0eb05814d1e038802ea58718ac3c351658c9a46ba8a5c9171142154a8a4c3930f52456c0ba513581de057a88bc347048143d62418496a1870d0412050a190ba248a247c48f0a15245638a87a885330a142624235853208d2438c871085d227e457892290eb21d448b4433922a227c219507d847e40a611086589fcf041438482fa9f87075c1334f618b8606fa7afc5bd27e1242e2e183d1809607020b4c04527d6469c95d40e580de4592031c0631f865064072914b1216445c0318fc3089644d41f2942100f103968a5890b222e018c7e1844b226a0f94226844f284245241e88f611ebe200c40091ad23b248d48ff9259214215d40cf807103ee) (ReplayFast.packedGroup 6 0x36cc6c592f703e6361ca19884123ba4f92a0ec03f0b5e4c442fc53f78b5e4fdc2fc88d9235a050c6bb803f26194fde2e981431b2d4f962e985af25de365a982c61b249d0ad60ac815509ee141415a8102a53317442fc5281859e29d2525c759149529561678a54a40f11c40c54f5b88d6185a73dc753092d0f1603c83c51005339e00c801b0b7e0d242828c778d56186c912861694971d7c3cc4a1b909a22541ea45db8b92127a083ca4b1081001e50d803106760d34122850909ee001c6ef843f1dca176c6d3804b29923a0c63b8ce71e4210142018f45020e3cca673c42916ad31de7828049009639ec7078c771e4210a41ec8ce698ef0d341a18a2f089609a45aa8e351d060cec1a483db07ba3ccc7a2929903fa3b1415d829d18ed39ee7828e7b16aa0f6c747ca491e6539ee05f93b89bd7292424c485594923c822edc00714363b940188ddf0bb63a0c02888551e8a0fdc6f592611e0937ae2e98f0490ab3b9442a88ef87be3c1242acee511de200c8d692bb10aa3d6a665c13d1d8923be03c805b1e09176e7af884125563c1402d83df00f1001e50d8ccb000e141427b85b780921262003ca1b000e16dc2ed842d1b25176e00385db14360cec1a682450b6e332c4778e7b1b2e367c11880311d1e481c0d5883d907a203c6f58f6d811a028a747c50909ee0f6c21f8ce69cf70f5c50d85db000e16dc477844b1af639ec6c948ef84620cec1a682450a1213dc21e88ef1b3537e63588db699970cec1a682451436001c6654deb889635ea665c5b70a1213dc21f8ccb149305540ab8a48999708c46654a498ada062a2dbc0311aee012c0248dcb2992370c2db8ddb1eda21563ac84f70a0a12622dbc5b50d4a06548ec88d91b9e0f742e985f6800f001c2db8dce8bfb17f41e345b7800e286c0188e8f1bb616dc1f48dd70ebe37aa2dbc0311d1e376c02d8079100646b48ec8a491b8616dc42a4a49806201446e58dbd0b6a4fdc95d8dd70eb2379a42ad4c9245e370a003c5db143600c419d834d048a001c42a8a491bf23a3c2258e0a9d1f016c35285ab07d6174ca0e4df99bf23b841ef8e7a9bf31a942d583eb0ba64a04a124a498462142427b843f14923b4a42ace8f10aa37e28d8c3fd1e013a3e28484f7087a001c118807706760d3412294d923620f9474751b180ee3c741f58e8f881a339a003c0071d1d3b3e1f28ed69d1f142427b843d04620cec1a68245199753645ab485588563be2003c8550b6e4fc442092ab0bb6286c018800722a2509402d844b1c01001e19d800704620d341228e8f07be0fa476e8eed0d661d946654cd1889637f2665c4f706761e740d2850906920af4767829f19a210fc6654ecf8ebe3b3a747ce2f1c8f1d7c78a4e2f9dfa0fd476940078b6e4fc441e880f046200c472380a3000e45443a9875b0eb23d041f481431d7137e6118833b069a091428484f7087a2d5a42ac23114360cec1a682450a1213dc42a8df91d1e01440da8201087e3db4717842d1d6a04f47114e2f82aa2fbc66580ef1c4618543ac8ce707ea38ba7b6c4f70a0a127a668ccd10c56334a747c077040e1d847474e3f878e492c03c4df984620cec1a682451669215611885db14360cec1a682450a1213dc1a48df90606215471f80511ec210fc15f8c7b1c8f1d4c2168ef49c7f450471f48558bb6286c0fb8e4710aa201422588a708b239dc353842b07ca119a723ca1b1c7f37cc046823100622154401880d014610b47394df99bf207dc0fd8e6e9bf3176c2f18a1b06760d34122914103da07bc71f8f611c8e19dc8b3831307ae37e475a8e7b885a46c271fce6f205638fc3b281391cf5391e00d833b069201442e18f61249e215c37882be90af0d2428292f710ad239e47391dd078d215ea6186da8bb70d342ed824b14360cec1228e4700623db434d93051aee012c6e594c91b8616d413f922f23b2215a982c69b046209fc42b84a123b2234c0d592079b26012c7394f6d8a1213dc6f18231087e29247744e478bb6092c50d80311c8e532490385b7245e20f442c827f0d4a1a6c7a48de31eda3c2402d915107d21d7c79b4e47869a0d0c2ed826914360cec122850909ee10fc72348ed912a23b2723c051049600c40ab949927ca1a6c98294c7046209fc42b84a111a6388c098813d1c8e3ad4172929ea98f372c1ef8dcea60b1a6c03c8803100220148d6923510b209fc1188dcb1b7a16d49fb92bb1bae379c98287591bb54f961258de31dd208c42168c7b03ee3d2435283f727c9526602d8dcf1e121a6c118827f10ae12844698ed2a40f53246e18e870d3609fc42b84a111a639ca662c53529312156018850909fe13dc282885500f2016c9ac48559ce60f7c73b45db9436176c42a94c9198a370c2db869b006205540ab922f107a21645178dbb04b2238c13e4cc589ee142450d843f06760d3412285db10aa1a6ca64815b02ae33140d5883d11ca2164469920701b237f2903c25904fd33160ad81571ce610b4662825901b237ca42ace870b6e378c0d5884123ba2152477c42b16ad21566f180311dd210b41e545db94360cec1a682450a12055427b8051087e176c7748de31c7210b41188bef18f606d40778cca8bb7286c025833b069a091430c869b0bb621546bb88ef1b8e07b42e685e7298e376a524c42d16ad21561188b348bb71a6c028804b0062)))) (q (q (ReplayFast.packedGroup 6 0x46b498083c698f7015c0878857000e14241a6833b09ee00cc63d81a5250208fc21d8ed32666501c7744c7b821e015c42b80070a120d3419d84ff09ee141463d823f26b2501ca654c7ba7da00cc087805710ae142427b843b24863b4c63d81f71d3201641e24c7b82b605640ce815518f62f8c500802f00a206e471380ef1915490e019805b2486016c087803300ae215c03c8803235a53640fb94cea9b3142408784f708762d02a67d1ff24b24db474a44678d42119a9f6c10f000e015c9f68856a9973a1ca63d23326654fb6113850909fe13dc21d933308a138e67438ec9272e38e242bcddb1b463c74780803307ca016c9f68856a933200c03c53ed88523b829f2d30122a14a061f892811ebd4dc60cf932aa6a304dc6e451498a764522995c5bf0692141430d85a70eb61d3c36d524d80f249348385281a34e4d42703c22d1699043e02b8e071bb6043c7a48f010bb2368c01993ed1dc1481e0ac815500a20ac27b2c3df1dc1381e703810f299d37d66e38eab1d324ca46fa4de98b7e0cec27b86170b2a1d643af87990cb1379e6e58dcf1bae4b9c96b8de70e8237a279ec0330072372a703c15b06760d34703823f000e1ae408781550686055c06c8269240e459a703cf3d1c0d3d6e3ef818a9e7b05540ab846d03153bc67788f0d16a609d45d04f0d84e609dc5ae4ef1969a2dc413c8b669c2f3c347b2920b1c2d381e70380070d72163427b85051496125a75cc5d924c139be6e48eb91d6a39bc02d85bd22a138fe6f48ef11ebe3a32703c0070d721be42c6483d86260afa0dfc7610eb61e62087c0070c361abc0878e070b7e4be432d84231c7e06fc79e8d771b0e364c1168f5f007a20f279ec0070c361abc2df865b1e7a292c717ce2f07d20f7c76e4a4b867613dc5254f4d806e00cc6e14f3d800e16fc97c861b0d5e196c71f8f4d03f611ac79e4f4d8bc63d6a79ec0070c361abc2df865b1c7e067c2f1833b09ee0d242828f3d0f321d1c36d895f0b4d3cf632d833b06861e4437683b30b4e28ac5478279156906fe2f181f7037d38fe2f1833b09fe0d0c27b931b0f761e643a087b49c0f001c08780571bb6368c77080331c0e39fc2de8f3d1c7e454279ec3df1e01381e6d194991c0e38fe02d8f009c0f171c97c842310af3b8403c8803235a0f1c2ba92611e0106fe0ce833b09ee0d2428294dd037e006c02894a10b4e0afc3cc86db10ae1ebc98d410f800e015c1a6833b047e4a047038ddb293238fc77083b700663cf4780805b021e01e412588010896204c9ae8e0a9e7b3cbc7a88f011cf7016c92182f29c7f3b842e38f01006638fc7a885dd00b605640ab8079100248d446392d127ca395a71fcf0100b600cc357861b1c7d043e019805b00f2200440992351006112c7059261079e47fc04680c30afe3a8c3f581f1021e395a71fc33b09ee1d243a18f4d0f3216e432c84231c7d381e940805706760d3411f94991cf6381c3a6932a9c0f001c357861b09fe0d0c70387b50ebe375c77e8f3d006617749304e078bc61a4c98d844b0496459c2008dd71dfa3cf4703805b26e139ee2f180070c361abc19d834d047e171c0ce84ff068613dc264932b1cf61ed498d916708d619643cc86ed0df6169c00d943c9cf7141426484f71cf54c6e1a683430d26112c133528180ae001c19d834d047e52640ad8159033a13dc2828d771b464a04a6392810bc6171c00d931b1b1607dc0f7943d0626532ca66c7471b6d532e0ac84ff06860d242828157097a049c17d531ba502367c6cb84ff0a0a4c6c9958db3097a1294502532b89ee14143a08496a63717849408d9f0402363c98d8db3265636da940c5e30b8e0674357861b06860d2428284010e9a1d9430b91671b66363c17c92252502362aa4cce471b2e364c6d183db1b3e50c63af8db69c8f50c41ef83f51e02391c77e54319da63b841f48edd0ebe3bd2a16c3eb1df1015e02b942b900e33466c983dd1b2d201e1fb83eb1da5015e66888070066015ca69803325633c2476992b120b1015e6688057100e00cca158ed30b5e112c700942d284950ae66893cda856201e6e5803929a6373a02bccd100ae374c354949880af33440198057100e1aa477c8ed700b650c202bccd1285617c428484ff09ee14149ac914d284e016402a80571e123a647008e4b22824f3417282109a5b3b4c9d98e72900f00cc2f8850909ee10ec2068807181f534c76948078066303c77c85d300b6201a607c19d02b205540ad8429266a2ab46508c0f0ba600bc0da80511a5a03bc71354c7805e014424c54c3813e1f92a4ccdcf0ba6016c6e58039100f201c452542b8066534a9d9c05b2855489e1398b5499a333446cf8a49244e36ac34f8d931aee4ecc6cd541d94924fde28484ff08a124260338908a65302349945227800e36dc3568d931aee142427b92271b3610ec3548429176d489e9138d96a7cb128c093532b8d5a186c2f487af08961a4c6bd824b011a0184995522788964b140308d7a99a3489c6c98dcb27ca17ec8fe86a91dd23b5c77a8cd1100248d476982f311d63bc439f8eec99a3509466853e580662374955807900b63b4a968c05b07a5489e9688803255646b446e93e5244d4b46a0e93f70b5e4b448d688d920b2489c94c928d0baa3ae46e78f091e223a64a1282e722ee3802a0ed3f71aee363ca0e85d10baa) (q (ReplayFast.packedGroup 6 0x9ec35483a91b3636dc0aa81571a8131ee0388d8b00a6365c2f081d1109221646748da7002631ec13f869f0d5236ac2258d9a9a8315c40c741e583ca365a674c2310d4a09fa63dc2271b79224e6688da2911705540ab818a879f131446041e583ca367c05f850902aa13fc0ab818b0ada114a0f2c0bf0a1213fc229805718f6362c0398d83094e132427f8505097e35dc1a6833b03ca092c12c8dab079e09146d3823116b10f3e02b80731aee014c1a6833b0d5e224c1e78da303ee08fc6c3822d19d10f3e30d80731b06129c029802307ce174c1e78891112a476446e943311d6361c6d785c703e6493c6c786d11b66222c2fc48938bd6186c34980731b06129c029802306921414a118893079e22448ec81351afe35046d194331b0e171ca1b924f0e621b6a6a0c61b0bd60d0c1a485bf26e2493c39082fa91270f5c1f38dea83cb015c63d8d8b00e6360c25384c909fe141425f8d77011a02fc029834d068635040ec81e103ca09b46e186af018a4a8444983d5079e174c1eb8deb9b46372e2df86169b87129c6bb834d0676055c1228da70462336c0848c329b7b08b4a348d8699d3364c1ed8d83094e132427f8505097e33a46de9333081d36f62118d93007e0f6c7b6880b101e48d4443936d07a5350602b80731b06129c26484ff0a0a12fc5b64c7b80ae17846bb808d00a647ea42bc72509790ac60ac8155006a3d341588dbc856b41c404fc44b1b55015e04f805718f6100c42b807d067605541a184f70a0a055c0c4818b0ae20ecc15a849898f7027c02b8c7b1a81043e6e1810f07ba0fcc77e4dc39da63b841f38edc821f043c7804d418102015a63dc04909ee14146f5485780ae027c27b850514924cb424c410f87b63cba04fc057013e4fdc6a0810f1e3a07f46e5410f80ae027c0cf8d411dae05640ad85f11b86043c025802f1df20f740ac8157138a27ec20484d5024e28140858e4e821f35049fb8dc300ae001c30d850909ee10ec1a6833b0a0a08fc0878c7b0092215c32e85c5093d370e02b809f033e350476b85af1ba6001c9fb861b0a1213dc21d834d02b20cec0ad81f903ea08fc087845927e2476446c8dc3005e164477c865d07ba174c34a88a49b87116475e833b0692012471582bb053a2d3a6a0c057013e370c70381fd03ea35047708e7f1e0210a401f822d0b7a48bc1ec91a7078d350628484ff09ee1414354928125d6350499a888d0ba61fd4a199358a5d73b4c73985d3286616c4975528187c60fbc7694e07813e372c9fb4e05a282114a6e1c09f27ee370c6e5d1412771370e02b809f1b9607f40fa8ddb1b8601142d783ef1b9e174c98893c4821f374c1168458813f0d341a1815b02ae027c087826901b1043e04f928106760d34702823f021e056c0ab80d913321a0c5ae939b0d523c024ccc50909fe13dc2828dcf045a4d6204fc33b069a381411f810f000e0d0c13394c7013e4f444cc8a191c0e50cc42091dd1a825392703ce0b04aa3a8a50cce6d04aa37ca4ccc61b067613dc2df86ab0bc64f9204fd4c706860d34133833b1c0a08fc003850902aa13fc27b8e070b26166c2d08a19133208b404f8e6d1be6017c22b80c510322134a1a8e6d25c639fa703c10f298e0d0c1a682670676381411f80070a1213dc21d8e0727da2d341168e7307de39fa9f6c50909fe533a703c10f298e0d34940833b1c0a08fc02b850902b2055427b815b0876381c9f6802ea99f4ccc22b54c7a502373aa1ac6ab27cb196c34986f926031eec3cc52818a1213fc229928106760d34702823f021e015c003850909ee4c049fb939b08764f941f183d91dc14f960aa93e527db4fb45d38b0d01422d529f6c07d16022d040508b34a7cb05640ad802f29ae056c0ab8e7f0d520364341897aa737001c19d834d1c0a08fca6353019b8e48cc6e585e107b24f546f193332736376a940d3b90b3e0cec1a68e05047e001c2c8850909ee10ec32e8343145e391e34182689c0b142427f8453021e056c0ac850909ee10ec0ce8057009600bc70380071c0a372c6e383d90bc2019c0ad815701b2092c8e64e0582b605640ce804b005e167c2e3850902aa13fc0ab8e0512ce24b406c80a108a21a0c49e865912fe1aa42318ee11dea25dc3a994349c0f373c7698e058852259a087c10f1df131ee0ac815b13d627b401748578d5a3caa087ce9d00ae05640ad8157021e03641258857033a012c76b802f0bc2019c0e88937109a080c44a8f1d07ba47fa42bc5e100ce374c22c81d1108e47647af8ed6821f3a746e98057069a056419d834302b6099c7028255128a2504017804b047e381c22c4057821e31ec6cd8ef900b63cf46e9805710ae142427f845108a6391c9798e9d26024f9422c4e47821e31ec77c8d9b07be3b5a63dc00700ae043c42b8509069a0cec27f8c7b08464a0479e845108a64ccc11f8e4726024fb42148ed329974bcc74a53ed9b9e4bcc6e3528198f635dc2148d9298f7001c02b810f10ae16fc28484ff09ee31ec6bb8d972502361c21d8d93007e0f649fb861b0d5619642298db70f2236bc2dc83c7110648d48ff8d8b260307dc8a05281821e142427f845106760d340d2823f000e015c08794c710ad06fe19d84f70c2e06fc10352438b7e490a63dcc7b07ca0fc476952438c361aac525865a98f731ec6e7805b1e7a372c713c0791006) (ReplayFast.packedGroup 6 0x4ab46e38e41229a1aa40198e6d168e25e458a8079041e2004402920710b2387c13f80db29850a060aa8157109221640c486a907520a02158cdd31d3a00cca6f92ac83d73504a168f1c818b015c061806f002603140198dc1026e0ac46e440c580ae030c03880070d5a3c5472b8df925e63a8a061c05700a6008c003850909fe26642e388d11e0238046e7808d0066381ca1288031002203443f881325c63a640398e4b0186031412582591e12186c2f5924f03d60774729861b00a6142427f85052592114c72d8e4f0cb2131c23593789cb7186c0108023067613dc6f5cdbb1c6a48326ddc4ff06860d2428286db0f221ed20f5c0070b8e015c011861b249e17ac0108013069214140e181c1277207ac11386af01464b2421187310cb2528436d48d180ae014c00988d107d6174c72d8073280a174c1f58dbb257237046f593509cb70fac02b80531cae00cc6dd91eb1b8d395e2e983eb24c138ae2d783c691a3015c0298ddb1c1600cc6fc8079100221fc7158e5700e63a8c2f088d09c57001c7058ddb00ae37e49948f490c36014c01980791002204c91a808d1332171c010802300ee142419d84ff09ee041446380751ea217ac9278e2b049638d49068e4f1ca71abc2294e4f8c36142427f86930cb2114c23587310e5e4de40614e358c361ebc35686929c5737e4029803300f22004409935c9333015c0298f4d1c1e01e440191d91c563c044cc81951ced38ae7a68e0f29a6015c0298f4d1c1e01e440191d91cfe376c7af8ee09c1f37e47808e0787ee3b4a6fcc3eb1ec937ce6f9920b1d0d37ae03c94250561370e8db878c9b4f013c6d347f18fe24ce26decf651e01369e2e3823d038135fe21b92689af7011c00980569a2305640ad859f0b4200ba665c50909fe2152477c50909fe015c42ac06908a5001e6658d7b1e4221546d38f05080a3d1477280071d0616f41eb933719963b940038e830b7a01141eb930c90ab05540ab88551e66062c6bd856d1e4121566bf8ccb1e0a016c77280071d0601141eb905500f220ec7538803044e01cc8d688ef00ad001e42a8013009e001a42acccb1af63c8442a8f45080a10046d38f331a224e5c6de4d11999621547a28d7b1e42100479984051a22369a42acccb1af63c8427b850510aa369c2018497199635ec79088551b4e100c79980891d8a370c0a08e349b8705640aa82b9020535fe09c8e5a90ab332c03b85f110aa103a688c13f1c69332e7728ccb1a2201b46d3803900e2383c7828d7f00a6004c6bd8f21069a0cec0aa815b00f2200c40091ad23b248d49058f571b8615d42e983c71e8a108c35991671d06090491780bb2991370e6658d111e0a35fc03694151b4d34466bf8ccb1a22369c01c8d7b1e423a9c6d38f051d1e014c2f081391cb601bc70794df11a134467538d7f199635ec790834d09fe0d0c282806900d6292470782671e0a396c79984bf04aa129c6884dbd82863b126bfcf0507b63ccc42acd7b10a9332e0038f0519963d1477283dd1b7a3b942118ccb1e8a35fc9918da69aff16bc2e980391afe0f1a6dec34d067605540ad80b50172013c1204d7f80b6220c91a94089997001c6658da71afe36ba665cccb1dca3c141ef8b3e9997001c6de8e351b863a9c0fd8cca9b870d34003833b1b7a38d46e182411d0635ec790805911de220c43f907129aa3d5a6efd40b084602e26e1c201199536f61a68159067605540268dbd048206bc0814dbd82aa056c05948ef9dca00e40aa80b9084623bca054daf808e020a6bfc34d067605540ad820300ae090402380b2907716f4022883b245d35ee6bf8d7b1bbe11741a6833b0482363e284815509ee10e405c4d7f9af6377c027845d09ee142421c92689af702746c78e0f1af635fc753807100ad35ee6d78d7b1b4d35fe6d78da700b200cc6bf80789b5f363c707809d00d2001a6c7c0bf08ba4ee26bfc801246a47fc7824d7b87ca3c126bbc53b02e935061f291b099d316ac2fb4c779cbe04e479b4c1d8a320da43c6446982261c5473242d5a2be0eb215ac4cf0216394a0f2c3e308d107160aa8157031106ae18e83b2813f015c0f28d7b00e2362c0378d83013e30740d582011b1e0b346bb81c51b4e08c419d834d048a0d241a182f716a106ae02b81e51af601c404f833b069a071412280531b4e35dc11882d51b16361c0d5883910fe37e415a8d771b4e08c428484f71b3610f4353842b19d9307602b801303ca35ec038809f06760d340e282451b4e35dc1188d971b1601bc6c18157183a4c3c6c381ab107221fc084920285ab362c6d5827b8d360b520e2c09f00ae07946bd80711b1601bc1a68343038a36ac1348257299a09ea0e2c09f00ae07946bd8c7700de360c0388d8b1b2e363c16688bf109a22542f08053254e0f541eb84a7038a367a63dc6b908a131de01080230bc64caa16ac257266241c20e2c5bf0042008c1a485050bc631da04fc05703ca35ec6cb80711b1617846bb8da3013e366c35483e3266a364a04fc05703ca35ec0388d8b1aee071412b809e838b35ec0388da318f60714107427b9b06362c6cb84ff06860d242828db30602131c25682d51a0507166bd8c7b00e2362c0298d970bc20744424885919d2369c42391d92866361c2e3801302aa055c13d8227263a071213dcd7b00e2362c0298d970bc20744424885904fe))) (q (ReplayFast.packedGroup 6 0x2004409887f076e0d341a18e010fd60234784826d20e2096474c80c103ee01cc4f793af1c9500ce28484ff08a215fc003803500660f146e38e7700aa3b4c4bc82b0878b15fc0198055000e05540ad8e9900b2201411e8ed3017600e421183c4900b15fc74c80590066015473b8ed3056300dc03c8803235a05540ad883b0562502a019c57f00ae3be440280530042008c00380350b7e373c0198079100221fc9dc80711d3241c4784861b0d56178c32c85a71b76303a3f5c0570fd634b2402c42318ee015c029857f006a001c6e78d2d006601e440288a71bb531de211805700a615fc02a8035000e373c01980791002201443f88a71bb6178c3f5807100de3a647258f1518ee4b947884ddb88ce3c222bfc57f1e7a15fc01b80391ce6001c02a8dd382aa056c6e0c23d0165031601b803902aa056c79e8e73086e03122bfc055000e15fc6bf8dc127ed371e0fb8da69b8315fc00380350b7e13fc30d86ab1b82196432d8423086e089c11e8dc70cc6372402d883b299537260ad815704ca01c406c4dc780b6389c7394dc180aa15fc003815502b602d432b80b29333008c92e457f80aa001c01a85bf00ae008c0108dc70afe186c35585e30b4e1fac03889991b764c6c6074dbb8c360cec27b8dbb0f5e48324ccc007006a01546e3857f0fd616fc30d86ab0cb2112c91947eb80ae00842df85e30046186c2d386ab0a120d3427f83430fd6099c349845308d6396c32c47eb80ae00842df85e30046186c2d386ab069214143f586db0de21bb4a1e92510cb51fae01085bf0bc6008c30d85a70d560cec27b871d0e8e303c906846b0cb115fe02d8079100221fc4018057077200d428484ff09ee14144cc8dc100e649842ba857f0bb2378c7098e5f22a202343f580db026e38e26e3c057006a001c69693f7000e00d402b8d2d00b601e4400887f0b7e1ae44cc8dc10bce016c03c8801246a459c6f9880323b246b430b81fb1cde4fac70b87590e82379c71f8f5f1cf63b726e0cdf527a24ada4ccc05700e24bcc4cc4d2d8042008c2df834d0686186c35585e30b4e185c6968693181e112c0ec82669a5b13fc1a183490a0a1c743da87530db5303e28484ff181e1a4a673c3c7234e48ba63bc50909fe38d4607c0d508a523463b2823d040d0ac621182b0837f092c6a04055800e00d40df80550bce142419d815509fe0d0c0ab84510d72062c0c484710ae2372c0fd83b2832b28bc35c84370ada11f202ac035037e179c0098057000e142427f88d104ca114c6078e2f000e00d40df85e709fe1424009805711a2099400d85bf08a610dc97c8055044e4dc4027804d006234b440191d9032a388c73981a71d6906560038035037e179c27f85090026015c4688265003616fc229843725f201541138665009e00c40ca883b1ced303e2008ce6832b001c03c9261100615d42ee91ad23b248bc0ca8e72837f06fc0098057009e00c40aa8e951cda3a6402d83df00f220ec4018227235a377a4ccceb91d5506fe0098035000e071c02c8c0f1c5e06fc63b899927a234b4400887f20e207442f08f089a5b00c403c4c778d72004c02b861b0bc64c6c34888d0837f004c02b8c0f1c5e071c0278007006a16fc03b8c770816186c35585e3037e2162607c059038e004c02b8031000e00d46078c770bc623441258d2d1a823c442ef93d89a8317848e64d2d8e9a00d263bc03100b201e4400887f246a41c48ff8f088da3004c02b804f0d7210dc20086d0981f004c02b804f00ee0f5c51786b9086e1b463688de8945f28bc1ef83f11df128be7678ed293330d341a18269145d234600c801b0b7e0cec27b861b0d56169c3498deb10b31964057865a900f16f49fc46d18eca081a01ac035100e36f401a40c3833a013c0174035806a030c7708039000e05540ad8f0100b61b4473f823d009e02ec2118e268da33b842de827f80b600e4a1741eb9afe001a0cad2bb1d0e3a34744861b0da2171492740358186001c0f58195000200c401c80351da6174c13f86a91a5a388c11e94a91dda0a06960926684ff0a04003419580ee001c0aa815b11a2065405a8d7f016609fc113823d111a21647c6427f884638ac13f419591a20654401807912f3014c02a4195800e14240aa84ff09ee14140ad91ad23b2303c91584230176089c11e819491a3001c009804f133223442118979235a38ac769827f1ce61aa49d94999809e004c28484ff09ee1414113897923b206560ca94d326b125e6a4c805582b6055c02d805900aa3a64700826501b123460aa80b890b31fd40ca41eb818607aca6992b08563089c05d4281a4d209fe21b8ed683d7001c0aa815b000200c401c80351dd21a7c7698d2d1c4608f4a5480bb1dda10dc2d693451dad031611e80ba8187015c0618071018a383c0f58dc71d32501c75541eb80ae030c03880c51c1e07ac79e805700a601e4400887f255a095c02b806f1e12397c63b88c9026e3da43a88ec883d7015c0298ddb1d463d24019924c818b030c2258057018601c40f580c51e02376c751803325e503160f5805700a6031442692ab1e7a01e2062c1eb279a030c06281eb04fe001c02b806f00e23a64725929b1e2217a471a8f1484ff015c037807100a6092c13f8f011d323be414092ac84ff015c02983b904fe376c75180330bc24f6213fc05700a601dc0aa82b10502) (q (ReplayFast.packedGroup 6 0x66c14347ed83361fb210dc199043510561dd84148c8f0d943234def8a7637ba48ac38d1229377e29f8dde9b6f14fc6db4d2d86ee34b2607c369181d1ec62a587b0949314745244e35808a502a713c5e91c69388e03392b69c3f14b4a2c4e1787ea4b9a707c06b2509231e03288c68cdf1a6c2ec82590c3219ba6ecc54d1bb1038e15780e29c170dc4a334e078a5a523a485c203121538061c9915d123614ec6f781730e1204142604dfd8a1e118c2ac46478a2e191a6fcc517075a460c3234df58ae211f26f9c0fd02d520f614480ff107937be1c987a89bd70da428c882522c2057c9ee90669bd3075c94349158a6e24526f3c7210e5618ea6f1c54107421ed26efc41708da115a23dc51d08f615ca6edc53b22ba246c0b982d10f5137661d180d702fd375e29985569ba703fc380849a9b9f0a2c6654dc98a62144c2ab4dc78d021f0c05e4dc19bb2375c2854dbb82424e126dbc51d08da15ca6d5d21302e5368e29c810b02e5366e266855a9b1746241d94d878a6a1ddc2ac9073118219948ae9275017e05d26c1c5571aff48143d44d7b873a3f0a6a0c54f074e1ed2696c6fb0f2d339e33f80bc99a30d1c19b81af0481332e134826d01264d1a63dc373222e0af263bc373063e06bc88b940e981f14640b047b18d161c8c3d84a49882e11b421e4a2f82c220b448c878c943311d42b949ef8f8a150439287b092f313842b948ef8f8a15ca468c657239520ee34285a68fff1ffc0ba480588de4d3a3f5c72326051b4e1d3854f017a1ed433c93028da306bc10843c584ee2eb216fc3a726b50b762d791d525190ad616f832d05b9038e07186d283d746b49ff41bf8a46105c96f410f80d64792061d2d925964f8204fc15902b6030a02ac2a30359014e0339344806b0114985403388d6198a018c031277200cc01a809f000e043c0098d7f006600d40878d9700aa367c0378d8300e2362c2f08053000e366c1f093d524e623246d588971b66213c2f492b7049638d46db410f80aa00cc01a8d9f013e055c93d824b0062366c0878d8b1b2e0f842bf410f91de00c602a8033006a367c04f800702aa10dc6bf80b90062013c6cb8d93044e361c1ed890c818b031477e8ef907da3b4a062c0c51dba0f8476b40c587b60f6478c40359af6001c0ac815b021e015c6bf80c5033e00bc01a81fd126d03166bd815b02aa043c02b80b3044e001c93484231ba603141eb8157037e49ec12586d1032a1faa0dfc10f00ae35ec0038dd302b60d340ac834304ce06fc50c8941128a00ba0dfc0c507ae35ec08781bf00ad043e062805509fe1414036807b00d201ac25f8343069a099c0ab8b3716362d0c08583c4818b01540628057068601b41a6806904ce0ad40f584ff0a0a01ac25f8157021e4fa41e2ce4104aa37ba15ac4ff0a0a01ac25f815716d22db415a8b1e83d7031402b80071a5a07aa0dfc15b02aa02cc11392690846065441d40c59af603140404035a4d2001c0ad81550166089c2118dd3006a015408788051cfe3b840cac5bd078903166bd80071afe332a060c5bd008a065202aca49018200cc02a8cd11b2616bc6cb85d30a1213fc6cd93c511ae48d4228845323fe37246c540c1818203145248cca80ab292402a80331b46030428484ff10aa031699180568183015428484ff07ae030406284031af6234478081bf1d46114c477c50909fe372422841bf91de056c0ab80672492382c0df80d891df01b40348ea32492382a468c8d1000e05540ad8dc111dd234647783d70a1213fc42a880490773b4c74a92491bf920160aa815b016a108c059822702b2201401788d10b5e0f1441d845891a33b5c41dc6a912fd20160ab819f277249ec12586d10b620f143f5ced30afe3a52368c50909fe13dc28293591cda15fe0338d40878b011467340c580aa1034019809f07ae03146c94195a5760a8c8ed40c5800e10dc0aa8d7f017200c40278227121a361a060c3d700aa00cc00380c1018a365c6d18d8b00ce06543578d93271236aa0cac0c500aa1032062c40311de031400340c1800e03040368057018b011c01a40c18d2a0f5c02a8033000e055404f8d971b46174c2068437006a364c05c804f114a089c6c388d923b20ac202ac03300aa101ca184055800e16fc01980c100aa179c30b81fd2861015606080070b7e01542f18d2d2486185c02b823d0eca4c8c10340558a1213fc062801300a60654019800702aa056c04f8dab1b1641c46c98055108e10dc8ec80bb044e08f46c382b1808a16f491740c58066001c02b80c5008e1b4402a40c5800e015c06085bf006634445258659086e03120f5c50909fe0656034845a818b015c99180548183001c355850909fe31ea02acd971b3636ac6c98d8b07b24f5201ac15502b602cc32780b48067001c28484ff006a00cc71782b118f6001c02a8033006a38bc06285e707ae16fc19d834322ce185c52581fb0ebe0ecc0f581d901820f5c0ca41eb80ae34440f542b187ae16fc30d86ab1a5a292c02b81eb8cb210dc51740c5800e00d40198e2f07ae16fc03b80c50d56178c69692430c2e234402b40c58066507471740c1a4a23bc2019c00700aa00cc062857f03d6015c0298079100221fc06080711d3241c42258f08818313fc2bf84f70a121414003803500aa00cc76981eb1b9e031402b805300f2200c8ec8f5f26b2) (ReplayFast.packedGroup 6 0xbaa86c70123f54a96a8492a50575542e487878c9fcf14ec1c9915d12363f9aa2fc3a128bd542615d85c9057d541e1cf82f8a7db0e7c9f64ec985123b22a82c5150c561e3aa81c8350665540638083752a012bae15e85c715d554061d9833f23f553fe4198821028953f6104821100da4722a7dc7d72989466e2e3919a8fdf189423784408397072c0e487eea9f301bc09254f78f8e4fa2a7ac4d722c553ce0c58399076545b68b69066a9e3153498c54ef87364ae2a76c7fb124553ae1cd87cb076552664169498a9cf0e6ca7354e98a0613d424c54e78f964ae292ec0a524ba00baa72c54f22f950e62f19438a9c717b43b454e1a3060eb26d5c5391b553cf60bd811d022e3cf2a6ec06900da099aa6cc54d22f94cde3bc8d41017a153c2f49336a9af0a243838e4aa187430c1d954d586e606e49e854d386e606e4a0354cf8f825312a66c5eb0d25532e2a587b70f6a1a1439b470586e61c143298796a6371c24082931aa993029404d54c78cca51b2a61c36922e152f6327846f0d89469e244871f0de2469a311d44d0c46169a98ac3930a764c54a3654a98d22415c2f68d8ea9430f747d3515b8726456aa4fc28905ed3cbe0358f2ea7130da49c4540f813a503a517c3690a3228baa4cc9190f1d523e8ed93b4a8cf13bc279845aa8cb1c0415e5461882e116aa2cc50708b5511e3a982c0a87f01ac092543d8c2a0202a1cc5e50f7150d604b927b048950ce2a28450a8630d4c283809aa85f03ac15d542d802a036241dc54b0f6220ec3db54258a720e4c48a81132629508e1568352a83b218c411540f8ff6303aa05c373037203ec15d5409a182414409b8fbea5d70da49755407808e08fa8adc21d04ce466405f866522b635daa02c1bb18f54ffe00b812aa7f30844104927780da49da9e5c06d27954fde06b9274a2b7456ca3653ed823a50fa346c3a50d194fa63938d40a7cb14dc72f4eab8a563aaa9d1d29f27454f7610e91c2a7b30e8c8b94e838c923a0a8e1c3a323854f46055823ea79b1cb409082faa78f042416d4f098a4e3c229aec54507421ce49ae53c58a7648829dec51508561e329b3c7e726cd4ece26b84831ba54ebe90e84bea69f0a2437f91750efa4d3a9cdc38106120eb29c4d17120ce3c060758f00a70b148ca1c5379a4aa1ba2478c54f074e23c29b8c35d0f154db639c87b8a6bb19fc3dc535b8df61f3c70351c38d06470a9a8c64d0f9e34b29a7c28922ea0e743bf8e94a68f06bc121468d8d1a1a1c8a646d3817a19cc3695345844a188a99bd17d241945de0da82ba91e323c48bb8f1ca66b1e4416052b98cfe4ae2999c7bd02594cc632591caa65718543b8531d9dca24926e7c33f068e373a98dcdef262b456c0b94fe79bde3f9c0b9530b8a9a1a0c06b9318a607068c8a846818d0202f296ec38725b94be6a3694611aed45ee348917aa5d7458441283730a3237ac607878d258b0d1c04e92c4a5cf1dfc11083528dff0dcc0dd86ff05794b9633286c2a5bb243c48c8ddb1dc94b360348082a5971c9c8e65135816244d2962c62504894b064129170a57b06ec37f82c0a573152c3db52b78f8647e28edc0d323b54ac60d786250dba31ea956c6250f114a8630881af04114a6e1098240a50f14643c65281a2c21e3293ec0d5257949ce0ac828b22e5494628c836924a2057a8d8c0d12361498607d949aa4bb08240368210a4a34654833524d837249aa921c52722f948ce03981eca35746ac31b521381ea03ec0175207868e09a28fdc37524f947ae1b98347055a08fa8efc0ff0325476e066802e91e307c4478807105bd475626e84c2a2ef45dc478807302fd47362a587b4a3770d1c19c834d20a946de1a38339057946c6065802ea34f0a3436d51898fe24df2575c2bd057e01440e04ae995d22bac2d3517b874a46f2311c41d0c454546145802ea29b0dcc8b9918f051a169a75ec5231d7a125a89ac52b02d541ce6d382c29e031b7416147378e6e3c027e1c5230871363e1348fc304d9142627b85091b1e10f282ad18f277a0d4a7e1c07103dd3e363e18ce69ed30e948dd4f65851a0d4a747ce8f05853d5e293816a9e9b0d4c8c782210b4d0aae1b982aa9e9301cc4784f4585aa488279ed17d24c93cde012812a9e671b542d34f2f80d20b7a790c21d06e600c48bd823e9d6b148c75a42ab84820aac1a94f1d8a9e0e9c3dc4f0981fe05aa782c68d0b4d3c0639885a69dfb1f0c0964ef988d61102776c72720ad3ba61c091849dcb1ff41d64ee1a0ce03ac36e849c9dbb11ac9114ed386f202c41224ecf81621102764c39f06a53b16089853902e53af628084389d6b064c755c37301fe02c40b54ea78c565192751c4e301fe127274ec4e30ee120f61ba883c9d3303fc1604e958b4e3a340f182f89d1f0d1c1234e8d8e421cac2d34e898cea19ec2d34e8785124f1a22bc54508ad3a0e1b981bb0cfb087412046778cee19f42d34e7f8eee41ca6c5c3971b150b761ee82dc9cf710149ba40c38bc2030a029c3e300a533a62ea8ce89cef0d74a5e4e738b7a477a737c5d3278939b61f793349ccb0f74962483d8e0220f272fc391288d374e2938dd280ab16ec02a4e5b80b65022729c529293d393e1b091349c970dcca0741a78082069a720c04d262938fe03792dc921b011448642e381ce0b8a71cc05f259912061de8480850f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c8b89195116d5956ad6837106de0db45c08bc5178e2c4c5ad85192aba22dab29c38b278d0bb612f82ecac870c5418d8292abd757acb2185a6a85b01a4a168080aca30c640eb8fef1af5593e03991c8ac9b180c3b7564b85de0d4ab24d64529f14f460d893d0ac8f149c24c5517874e05543bd837d231e545a36bc3a727d209bc09542ef85de1b5ab22c025003e0362799d17d1e66142ab21c99900520362b20c44b081158fe32986f70f2d1b5e07386d7052558f61429429871650a2b1dc525092d49be089926ea26b0de489a4df38a4e0de40558df2ac730decacf5531871a54c2b1bc549256955ee1ce957aac6b45746d154ff871a14ec08494ff02e558ce3968126ab930e54ae4563186e20e54ae5562f86ae0aa2b16c155037d58ae1d48190ac530a3cb0856278242376203ac11f00e958961ae878cac471c7c24484bcac431b743b3561f8e3e1ca4a26561d8a4e4b7aaa9d5532645586e025922ca78f20cc43393c6ac3308541af8850ac2f193c76953c7850a0c1c9e3561588064bc2b09c58b0b8e53f2b08c3191bd1583e18382a8ac1b02ac0b5560b86fa567ab04c1fd0edd4c6e1ce81d7072614ec6f4931b05f1581e396960589ae1daa468c37b11a1580e1bd86ed0f3158061bd8352abff0c6417c55fd83660822afdc6fd0b9557e611f861b2bef171c32c55eb804e008406c47b98742152caf586850f714cde1d3877b02ae463c99b91aeab771c94add55f5a5d2393aaf9c8b50e3157c618382daa66f190499b55a386da568aaf7c62504850a661c48298a34346847275567aace393aaf6d5930a1557ae2a585a70e6e1a2c3dc55e9809a040aad1c39b0f8e568a36cc6d909160a4aaf3c3052add57969af900caaf30e5c1b69578a53f4a7c32f55478726551aaf1c29105f157860eb839d22b5577e0eb839d233154fe1c3953e84931dbc1248770a9670e8c06b94b2a87b50f410355dd804a005c05a52f9a2ba246c97c55db86da19343eb95d98a4a46ba209c61509c6104aa98c5372a61575e364844b0d8156668b8906701d65662aeac3631d4d57461b495d0aba70c2ca708e4ea7a711bc9e955d1923e2494ab28ee4ab9f06740cf8208ab9b112c9da55cb8fa6572618b83b2ab8f1f4cad155c5836202bc12155c38fba568aae0c047016956fe2c58692ab7b043493755bb89ae4ad2adcc90f10460d848b8829b20cd56de34d87aa9a970e041c38d4aab6b042c0a455b3a6da1faa729c3bf2aa2394a9b6c52926d9522e104948b041d56c63328270ab5f0e5cad1536d8ca21bdc3ca51cb87424db2379c52923961e6431f86510de556b61ca8315076556ae37c8794ab531eec9f455a78a4a4832ad2c6252431568e19083b2ab430dc4acfc6f90a4a1e62acec69104d154be0eb8d7b04d60d1ca9755978c2a083aa3cc39d03ae0c54acb8835124637bca3687090cca51e2acbc315072614ec6bb8173017e0414acb8d7aab371f1c3da55998dba53d2903c171020a51f46f487af240d4b2e1d092caab2f0d1c6f451cd87421c9c3e391ccaa1f543c41355958f864fa2ab2c3692ac91fbe04e87eeab27121c2428292ab23075caa0548b8096522aac7c7c7025949be1c6871524de24526c5c6650e121e92114c22906650b6616c87ad038e19946c547cb8f96339aac6c6dd0ed1562e0f08266ab130bac1335587843a4634ac2c241009e560e2e181c2ab030a44abfc6ef24013da63488f68aafb1f2c096557ba2ba246c7f3834725f155e610e9193123e20c497c5577a372140491155758a32393aab9c6fd0ee155c643c956eaadb120cab6556f87020eb28c9c3690a3220948b09192a9530e5ca5452f987264be2ab6c709098155ae0248102a9530874a544ec587163b12a54d4a90d2246628c9cc0f23261e32a90c21d07465482ab4c82502bd559e413886105495596412916122e20a848335429822614e416d942902e5558e1cb83b2aac30a1428c80ef1c9e557e8d082a8aabb245c3fd8e4eaab7005c00f807ea9331bf42d34f058a320da4a4c8c0e8dd70f0424b46e7809e013415d45778dd615dc37346878d0e3c129ffd55327fe02daaacc5b10359555e30e845aaaab0afc02882bcaaa7007400980b6aaa300a400d80b29bb70e346ed8822aa9f14ec1c98172aa9b0ddc38385250f3935de1c98d76aa97148c21f8501093d552694f922caa8f0eb48af93c4aa8b153c06b869128c1106e11180a708354e3636e938ca75f15149d7554181ae5502aa1c665017e09aaaa0c68304d5513e08e944ea9c717fca71553fa63a1eaaa97c7af2a5d54f60d0819f04d1547e93e951eaa77107496f553986ea3c24952c0ff254954de15d9509038154d623786c2aa67171c32d55318e2a1eb2a76d4ed0f5554be13082f8aa5b1a2434785a6aa57120c26a95298a46125aa93c91b298e1ddc1c5814f22ba246c6bb82d3017e1314109826caa4b162c6c75523823a045c017552181ae3764a8c807304cd547e13594a703c200baa8ec52329e90b4e1c6853b1bde0b4c0b94f658efa3d92a8dc04d009e0b02a8cc26d04ce17ac0f7530186ee1bec98051e38a46478aa8bc52d02aa523499b861b0179545637d87bb1c0d3cbe7978080a4c314ac1ba9260aa274cb4992816aa2ef122c28540fb86ea03ec8bb51fb8e0e47eaa88c8332a1f20840a453cd873e4f32561cac3158a) (q (ReplayFast.packedGroup 6 0x5c163a3874d0e821d3c30486070c1643046539703adfe134465d4c8d8c0e182c64686090c0e182cb818ca6a63b4c74a255703ae061d1c3a6874f2e0a0a7cb83d0c1215a0f6c85a57058b864196832907aae07182c3038797193e0c2c3a387410e9e4322b80c60b0c0e32f2b7dc51b092d481684883db2115453e29a8559240a37ba279c50109e6125a27cc4f90ae5430e5d6845f176d35fe3048086995b14cc6bf4c7d88ca2e9a3cbc60b0b7e181c2e186090e9e1d043a687470f2e32b46db8c7ca0ff050c1fa90ac98fb1d1c3a687410e9e18242e186070b7e182c3cb8cad0b52453cb7d907f0c5a2d1463e836d218531f663c84cb0a4643d463e56fd87be443a8a7c7470e9a1d043a786090b86181c2df860b0f2e32b42d48ca71976453cb7dd0ef08465be683d91472182011408393eaa29f132cb7c8cb4995b5bec8a78ca7197613448a78ca7195a32ec22f96fca29f32b431591430c5641fe8a790c520fe43dc0b483db223132b66508cad09a232bc6508cad08ca5bf623e9126adf75bec6538ca10c5643dc862907f02d2453ab7dcb412df643bcb7f862b21ed5beeb7d83f52dfa18acb7fc4cf0a36125c2418cb4adfb021c7e256fb968e18ac8a147978e8216fc3a387970c162d222bbd2550aed5be629190f4a0cb41bc1ed90648f2f0dc43cb56f782120e2cb3647d98fb21e62b7ac52102d5458e28d84d322c53a3e1b981af1d1d4cf6a5f86590efe4cf2974d4c325d205cab79ce4f25d2368aadec2852b79373e146952d1b9d5bc63e99470ad6b1becb5a55b38f7647dc6a0863f2b655bbe2a8888b037d4cc61b887d726615a8eb5196edacd256863e995a0add70e943d956e98c965b9e3e791f6a8071a2c2a584508f3b138c30084088e0718fca0146518ca21c0c3ce56e586c2057ab1fc3911b054a8618f92a09d471c0475141e580c2079202ac37b2c7d01060208054a9630d84a5853458d124d12b71c34d0062189419d8244911f019c4474d878726361a665d53d199551061ae9440adc3151422954958a7652529e4c06f2791489630192249b8714446e154e186b65382b2cc3812cb150162e09404adbf1cb425e56dd8722272ab59c5332d66155ab37d68f2cde3e7c1f78fb8adb70d9c3c556d986ca0582b6bd2dd28ad4a061ae9280a9c353840b04c6f8a6614d42988c6eadab13f422956d38a6614d459956d18a6a48f2b67d19528ad5b361c28da2ad9701cc94256c9904a303c04e8373048a0d1c6f5523b870a48eab63d45716a559d6b3a8b1ead8b151425f56c3a6120aeaad3c4f92b4d5a7e00e8013016547a6b4f91e8ad830e4c73f56bf89a213345d456bda0be12f2b5dd2bf1cb5188e2d382210c455ae6b4796919f3e5a447dc569fad3e1544b5c86b50fba1c04489921d23be127ab5cc54d2d3e15443ee870108b6477c28084f3093d5ade28084f309355ad61bb879cacbb59744914d7f9afe1562b59d41f11815ac6299944aad5f0cfc19a82bca63f4c7c22d56ad804a005c05b56ab8e02127ab4ac19d2d2949361b98241249a0912b54c52d0f395a9e1c38e7ea3d315448f456a589fa141c228569f8fba5a7c9d656a38a22144c58b56a1868e0a246c7569f81a603342a681572d3e15440be87dd0e02064c1ba950d0a4e3c241a3834b2a3645f48a84f0986ea3c229c8c48727213b260ab8ec89bf30d946fc569f876215440c9876301fe1c0424e569d92ce117c4af569b8eaa0afab4cc241009e02d2b4bc35b02c15a3eb4790e707be441ab4ac1a104815a4eb478f9f2d230f747d4568f87d60fdc866568da8ae3102b45c62500615956b2a8b1cad1304dc82356878b82170c15e5685acce2e6ab41c5af12115a061ac8c36acff37ac598567d96c22dd41398ba4acb713bcb2d4d838a66360ab3dc529087159e61ba9303057e0af40ce9212acef14ac21c5497963a2bfc3238b28a7230a2c9c843d18b8e0f420b8c535292e05c2b3acb651d8a2db2b39c5110a26143c60b44938a22143c5dc42b989320ae424b4015802a004c06c448f8926123a7a6c3731e9959c64128646acdf43ec88f83eb1f611cc61d087312bc559b629a949702e54e9e3bd8289274d59ae0bb80e8a93f01bc038949eacd315440c9566796d609cc5ab56658a22143c63556638a224dc2b30cec517114b069608b3cacbf14442878d54a2a3463c8a88352acbb22842ac4ecf8c9e11bc767565b89e61142b25c3832c9559661848e76acaf4584a2b49c793b6271ca2b89e6acab515c598564b870230eaad5c4730101569e280845aa9330c2459d52c1a5822cdaa14c35906ba2d7a79bc01d1e6d4b061398b3484b70e3c0a7825aa50f1bbca4c51f78a4a56aa8c8c1572c9605fa1a1c343168945c61b4882522c2303c943809d2bdd0d0e1a1854b1702517c5c89171060e2cb4a2f8b9117020a141cd87b50e120e6c1379429177945c62a5945f17222e04183818117022c4c2a591870d0a1a2ca2f8b9112ee25cc1cd87b522e22f1c1b895a6a2e304b45b7854b07361ed4384826f177a0d841c4828501de043416d92c110c90d0e190834286ab397c8c88ea684b7457443184c502de096c16b4343acaa2f245c08bc517220d0cad08bc686870d54596853b06c650945de91f707660d0c1a2839716de397c48f91611d4e06fc5da4355873206041d98b1306aa0dc41b680ef178e) (ReplayFast.packedGroup 6 0x17a44818e128f4f128c1e989031c050f2616381ff0792240c6fd43c9849a21fc92f89031c310b2612981f5049a48d492c8e9a84a700040fa81ff1cde23648d6825300ce0f2476a425383ea07fc1298203049a39bc46c91ad246a0d3c1a287a704d201ac02580810bd23a5c74d80611bee00043bf877d0ef606742259641059212dc9d5873d1c7e3aa401685c71d191e9e74d80611bee2a3c480425383ea07fc126923510fe094c3d38e9b00c237da3d3d2e300ce380a129c7a704a6092c7b88067039e0b3c7894f7186960d1417c8e9b02ee04a4547c4a3246d094e1a5834504a51e9e75d80671d250b2674f80671df5094e17c8902849b235c0ff81f5040639bc7618ea51e064b6c10181f503fe235c7378ea511063c0c2bf82031ea63c0c0fa8ea51aea07fc761877f0efa0cf41a2877b033a092c12b825504a609347a58e0d0bd21a4c225937b254e3c7c72c82c705921cf4ae184b71dc610243d385a70b8e17247a38f711e9d1e9e3b9877b151e2aec1d587a69ee316cc21383c29ecf4b1c9338f5c9cdf0d3c1a28f67223a3dc4125826720023a6c74b85af1cde112c74f5001a4ce15fc76a8f0f20023bfc3aa8f169ee344747b88ebb1d263adc2d78e6f1d7e112c9248dfaa23b174c2ea8e9a9ee31dfc3bd92c71ee217a43498695114a3b9c7138ef69ee3499c88e91451de63dc48008f3f0eaa3dda8a2c2cf1fa216bc9538ed4a23b3a6c83f8e969ecf3d9c8fe8f0a9ecf174c8fe8ead24ce3d9c77590011e721d547b74e15a23a380c6fb89091c29447691a887f25c63ab49058e9aa2373c0c77183df1b4943262d785ad1ddd23362f08e390563233415847d986e21f62863c7dd063a558a862c4630c56370a841d083179618d45db50838c5e18b45dc507f8b5e0f7494650658bc617ac1054ff5894a177438d4fd18baa17e21eac065095a0f527e3c2a123113e3e1a395889b5f375c90d956e993f19a473f4c7f86ce18b46e1468d8ef61a323ffc5350a221ffa474c3770a3e514a453c39b2b35222620b91e0909300e42da930c8d97100c6d744498e9a1d1c444844918fe07f4902909e8ce3229c64f8fae88931d1c3a68741018e22244248f8f08920f5c33888a721ad19c609d8141207a406c2c0c049245911263a3874d0e82031c444861110923e3c1eb85e507ea0f6c7e385771e2e3ebc78a911d040616e48328045053e4fac41c883f108221fc47488f923ba1ba41e585810af61b2c2118e391ff611f42258449088a446c12b8671039e1e7c163873d0972159c2854fc78e8e1d343a080c7111221247c783db027641127c7d0ef228e449cb7c820320f601149f5883910fe443c2f080671c7241c47c7484988ba15da408c465170500f601e822d1eda2124408857510824fc27c7cfff08964512424ce391eda203c4244d7f9afe3efc0a08f809aff050c09e90268aef15dc88290d707da443a63fc74d0e8e229c63f8c9fa1ae0fd488748898e8e1d3444488a7221e1d1c3a680c71112229c0a18c7f8e8e3eba473c13b1f15229e4538fbf07be43ba453c3db07d23e922bbc57721de0f64893457787c215da444c3d7010d1fd639681248cdf04fc80a40c78e8e1d3c856874d21821d0486480c71f32385c4468809007231fc03c805b2169119e02c8078818f31fc3a787410e8e432485685b90e9a43042f2866f217a031c7e884290786220c443888d246a229c3fa888911ce42d401f842908ce431c476908320be01b40f691412072092c7fa806526c523b62f0925691cf42d4253903920be47fc841488984064fc482d40c78e8e1d3c63f8741219242b40238889218a239c82d80452576220c06381fd11d9031e86488e720b6011495d8883018e23b684193992169239e1018da691131d1c3a7866f217a31fc3a090c9215a16e435384270786221c44488e511f2239c31b85810dd20a54476905b0406560a476c7470e9e42b463f890d11cf089c117890b20b519be63f874f0e821d1c86490ad0b7206542f28405193e185c35c86b3218a431c469866f1fa1234e216803f11ce234a337c047259a42d47fa920b11da19ba64fcc7f0e8e1d043a790ad0406184482d890d044e08bc11690c51fa210dc2c68e07017131fe3a787472e0d15de87283db220906563058d7f020f1d343a3810721de1d1c3a681071f7e1d1c3a681952dfa041e0ca8c7f0b7e170c2d4874f0e821d1c083907f193e3f1c7c78f99008a0a7c2bb93ea993f1d1c3a7819520fe3e920d6d2550359041e0838fc507ea43da083d07f0c5a18ac7c78fa5056201140834797a16242941fa8f92832b065430585bf0c121d1c8fb8ca8832b31fc3cb860b0b7e170c304874f0e82327c64497010e8e1d3c30485c30b7e182c3cb8c7f193a324418290ad218a416c315862d03295c06304860b0e4e32ac304860b0e5a328c3a0874f0c12170c2df860b0f2e31fc64f8c9d0e123224b80827704f2320c63c83792b0d5c061c38537289657445f04c9f993e3272b7fd1611839327e13c8c7b18f131fe30586070c12329cb8287470e9a1d04303860b0f2e31fc8778c9f2dfe32d43968309192d5bfe26596ff19755be6b7e8fbe98ff182c30387410e9a5c0c63f4c8d80da4b8263fc7470e9a1d043a785c30c0e16fc305879723ee5c046469705193e16a41848c9705121bfc63f91430c6a5be2b83c74d2e0d))) (q (ReplayFast.packedGroup 6 0x38fc9ed84a325a236a2004d23709ae18642e485910b5248dc2ee8709080211741dc8df7049a1dcc3bc819d001235d47a786cd1ac61e843d18f550ad61d8c76185fd00a207b444888cf0332066c5778ae7079f1e0c3c283cf0aa507b638483450696231c9058e591c1a01bc0709285025646c40f682f89ac71dec65f40098c3217741dc877b0be6235c91a80090fce1b346b1870b197d358e6b192d1080636c2004c5dd0be6235c91a80091f9948de2ee870908020ee46fb824d09fa140c7988edf097a16bc91b85c70b923cd479d86970c321b342f988d911ae233c91a8197118e3a843b6943b1ca948de2d78df7049a1dfc283877d09fa13d43bc877b0a0606742d392371e6a37066d386591b82108c01f869f276148de34b8619124e2bdc56c870b26cd100691b84012492495628184f5092d4926126943729d149066558ca70cd2320a91bcdf7049a2cfa915c6010b4d48163bf87790d7219628a2d14507ca0f7c76c51459b3a0f646ca48458bc62112709c24d0a0e13d421d8da7087137de8a282531bee1d7c7094df79bee451488d4df7a28a0bce6fb82f31b31462692091891b3945161eb8f1b849a021a522c4fd28b11e9e3d38a451dfe0f6478d4a4587da0f6c77d47a79daa3b641f08ede801b23cc47b87e7101e003405145759dbe43243aa8ef6850336b46c6834f068a09a414041d5909e0752140c257190109362ba8281148a07dc1268d990f4e3c0a800c6b51e2d15d652281f705023c0c8009145240a15d41408a4503ee17ec78145758aea0a0477d8a4503ee3c0c3bf877d0ef21a54352869f1e0e3c2c2e38659260a47f6235895ea28b0a0476a4575948a15d4140900103e63aec0a1813d1dfe12547144e179d863adc71086a3265d17f67a78ee31ea638cc3668fc68aeb17f4312857520020a0452281f71e063d9c46c91ad1daa00e49d545fd8bfa15d48008e170b8e3b9c9028f669c2f17f42ba900105021dfc3bc8f0f1daa1aa493380391cda23646e891ad2456108c8a28f068aeb0a0452281f71e0629140fb81f3050240042e6824d033a15d48fe8ed508ba1dfc3be85d10b9e385c2e385a7081a3c2c55a86ad1e2d385e76380631eba17ec46c91ad1c2e04dc79a8a8f1cb947f635485fd850229140fb8f028aeb1a9c76a85750072109c2fe5001850209346cc4a8f896e41da140ca4503ee09341408da51b2a2a3c80091fc800718a400188cea003174c8eb4a8f948a07dc12682811b4a0bce1ee8d94850329140fb824d0502446c52281f70502016c7718039151e200491a82f300b649642ee8f6ba0023d4a179c05b050229140fb8ee300722a3c4009235100646b47988e1705e63d3c7a9873f1ea92a3e52281f71ed50a0652281f305020b7475b428180b639941408eef028604f45478edea0ef1df43bd85ed05ea1cf2140c3eb0ba6016c1404a45849a41dc5228d8d1d2e0b7474d520591b246b47544a45948a093483b8d9900ce47f61268e651b2947861ee937ca3130fdc76c5147807201e28a2c23d0cc1291683b8df720ee29148a387571dee00e48a25147a0ee451c8c488d727323b528c4d077228e23648d690c925dd451e8648fd0a28b16bc986919f1fa144763b18f54a0ef2914100824d1b4a3b8c7528f03223600e49794a45849a291410750018e923d527b5c24d223601e2749c1431e6129163018a449cdf15c478d4e1385923c5a522c19d0b86384c749824d0efe1df42d38a451daa00e473782530ebe3c5a758c6bd1e2d39be73787471e2d39be74d80591e26537c97d4a4589fa0d143bd834b0a0640041ef907705f2291430a8abb14ea0b3c38a8eb315621d7c25e4a459d620d3c1a286110c2a39bc1348f6b04ae291283bc4f50a061d043a68496a003400477987471ded400674b92fb109a22541798edf0ebe3bda709ce131d2609346d290011b6a1d1c6dc50019b32363416792a704a61d7c6dc4f7187d6016c99f4ea98b5e0fdc97748df91be4bea749ceb71d263aec7548ec3049a364402c8e649d5309346c88ebb07be3a4c75485e31ee13aa67498ea91ee34f547654ea99cde1ac47684e6f8efe1dec3498e19849615fa709c24d0be2083a6fdc42d078d37de1f587a787ee3b521e4d2351f990b2677b83df1b71094e1298da11dfe0f7c76f425384a636541f48ed484a70f6c1fa8d98849b093412987a712020f241ee82c8951f125471247a78f4e094c12681ff03ea1dfc3bc911d12022a3c6fb8dfb1d763a6c7268ed520ea16bc423887f235a235c2fa86950d4a3c1c2e38659086e108c6e8803f079537ee1ee8e491d2e3adc83a82cd095a212c09988b51c4a1c6c24a86cd1ddd37de78983dd1de51e9e02587a704992a3e54783e307de3b52547cefb07ba3b62480c90107ba0f9c76f49019dfe0fcc76a47a787ae48b21e4c7491e2d0b263a48ef684a7093412983d72c35094e10181f51d4a07fc7618e59059a0d141a7804b049a0f5c781834b05ee22fc9a682671c1a095427e817f1876213444a85e100ce4dfa126c20304a63c0c1298203049a07d49cc8ea484a7093491a887f03fe094c16483c923fe39321e4c5d527c247fc75d42c983ea094c12692351c86447474d806524b1094e0fa911d049a21fc12982c925c6074483b824b079248d443f907120ee0b1c0e8824b25c6141c3be84fd09ea1dec28187a70e7a) (q (ReplayFast.packedGroup 6 0x1f746534401879e054c0448ef70ada16b42e986dd000637dc12687790ef60d2c2fc8ca91956329446c88d70a2258fc6c191ad246a320c1c6839317ce0f0c6488c2300a236e4a278080879f000c2008f6b1e6107b612693e282a7000c20081531e623d3c3a18f5282a7054c2d7857482a70224126815311b2235c8d6887f246a2bbc0f68ecd1dde0f0c6d885fd1cc622fc3c28eae8787174c72d41eda46a02240018df7049a06742e4943703da3bcc75b8e2505a2100c09e8d9485a348d43bf877d13f6169c2f691ff1d2d07b66fb930d00023f320a9c5d31bee17e2044c0890006054c3b18f7682a71d44044c0031e7e1d2c7a140038802054c00181ed0112103a0f6c4e30005002627a8503093d000e0a9800903da000c3b18ef680070b442008695079e09342fe875d0bba0ee427a850300062b9c24f40038b5e37dc126858b0b8e50ec0018db11eba3abc977919f19d1000e2d786cd0be623648d688f51d524c341e186e3000636a2168c4010d2a0f3c12685fd0eba17741dc84f50a063d3c6d285b90d9a12ac441849f15ce162c2e3943b1e8e3a940cb87e70c320b447a544ab8b7237dc97743cfa23a37dc2ee824d0b5e17cc46c88d7235a48d44638ea9010e36120f6c7091bee093427e8503097a07b472a84ad194507b676f80090d2a100479881531bee093427e87090a0612f42ee877b114a32ac65188d70e2a21fc9018c9105ca3a820a9c0090d2a17743848401077237dc12684fd0a060f3c0a98f31097a16bc2f988d7246a231c72a81ed1e621a542f988d90e121dec4fb8cab19461c2c3b788cf0d761ad479a86191e7107b612687f3081d054e20081ed0012054c168c6b51ea9054e0f68401049a00241e782d10bfa36946fb8f4b1eaa1aec7a385b502a6186423989f7095617741dc870b0b12225472d44ab8b6a177496892b311210b46761870909fa0d141a585031cb2131c17d84ad05a2324a0a9c77b02a507b61e780090d2a17746fb824d114a235c91a88c703da39142fe8e5b1b2107b66fb824d0ef607b40a9c473195505460a881530fc907b66fb85dd0d2a229446b9235118e16bc482877303da396c6dc41ed8bba1a546fb88a511b246b446e92ab11ae48d446385af120a12ac3d0877308ba0ee435d856b0f0607b23b9c24d0bfa37020f6cdf7114a23642d7824d0ee61de43bd8d711b5207b46d89437265e36023c1c5dd0d2a5aec45244ab849a12ac35a8e610bfa3aa46d644ab9bee09347b78e6b1d6617f48a08db90f06451a1e7cef708023b8c76f8d730012177422e83b91bee09343b987790ef61aec35a856b1dce3bac2d592c711b2235c91a88c71c9217f46ca92d1095607b43aa8eee83db186436688cf0332066c5098a07141a1e8c1e740098bba37dc126800903da32f465a8edf1dd61d543b190c91ac6450465d4cb583da32d43bc877b076215c43f14cb5997a32d40f6800908ba37dc1268f1b1aea32fc2b5877b0ef2329c6558ca9194a14442998e7f064a37c63528dc29aeb16bc6fb8ecb120a35d47564dc18f0a390a65eccb503da1c242008df7049a13f41a2834b0a063b8c79887631d8632f42fe8e59098e0bec9a04cbd8bba32f26bec2f9246132d62718cb4997717e446b9235197535d61268d7522821e0c7324d7585ba36b26b1ce97120a3ada65accb508023cc43bf87790d4a11acafb8f34997f16bc6fb824d1d8241fc46b9235120a3a848a08cba920b019c4824cb58012177438484011bee09343bf877d09fa1dec2818d6309c63b7c25e8f39081e16bc04485f30eda282c65f8cb511ae172438a887f249e480c750408989ea140c04484969ac717747718f31080632f6a0a8da48f07093402d80650f0532ee6fb824d118e3f3402d878380c238246be8df10bfb012c20182fe83db00242ee84011bee3d547b78ef70b5e07b47b186a50be6235c91a844b1f9a018470d41ed8b5e37dc126877f0ef2369c2e386592a6637b42118227007e0f1c443880f1eda112c70d40098bfa1a7c20080090b1617f40f685dd0e1237dc126878321921da42f988d9235a2b9c5f3cf751dee478471e4ae780a250323c1c4010012162c2fe81ed1e861c2433285ef0bba37dc126877f0ef250dc77b8e3d0b5e010c2f988d911ae46b491a83c7118e108c735865900e63d8c2168ded0d960b746dc41ed8bfa1c243328401001217bc2c585dd1bee13f428181ed1dbe12f42d7878315ce3cd434b85f311b2235c8d69235118e395403982e523ca38c49be87571e752bbe9248f3a95cf16bc6fb824d0efe141c27e84f50ef2140c6e0478383da1c24200876d249207b62fe80090b161e0c0f6888d9bee09342718ca683db1a5c0f647839bee09343bf87790f0619623c2c04b08064dca3c1c69f08d6329a2fec7090cca100400485ef0b1637dc126877f0ef23b8c7988f550eaa1d8c7a78ec30b7217f402881c103862b9c3d087831b4e19646ee8423007e4ca41e38e0d111a01c440487851b4a016c03c47839e621d547a787630ef215ac22e824d069e0cf47a382450d36058c65e8cbb17ce1e0c2a996c911852b9e126877b16950026004819d0efa1dfc2d3824d126d1e1620180848013171c004869b03db100434f8f46801310042e485c70b5217746fb824d00123d1c7738f5d0be6236446b91ad246a4784463920b1c6e397470880e100de) (ReplayFast.packedGroup 6 0x3a6c30c86cd032e1f9a01fc00304fe1804001827f0b8600fc126877f0efa1de40ce85a714223ac4505862b08d6280213fc5c31bee09343bf877d033a09fc4fd85a684ff3aec1a2834b0bca179c7898d7d1d3507b60018ed5021e09fc01f86a5000637dc12684f50a0636640f68eff0bf623648d688811c5250dc24b427f84fe043c16880031e1601dc2f88df7049a0f0c2079001194d0f0e785900111190b46352803e84ff043c01f86650b56000c6fb8ed511a6374482c88d911ae46b413f88491b3109fe0018ed5007e16ac6fb824d04fe1b2c77f82d1110250dc71442d19daa3c3c9be932d1c5109fe034806d1c2900fe0018ed51e0e09346d38dd1007e09fc78182d11e1637dc82c88d9235a38ac21180530d763c5a168c24d05a236641e882271b4e374401f827f1e0616bc6fb86af00a6108c7158887235a203c46c8f6d1c0645047e88e9a85a309346d38dd1007e09fc78185c71bee1df416890591e161abc02983c308463a6c715924b08cd0f0e982846b13f50b462d7824d1b4e374401f8df7262109fe1268da71ba2171c6fb877f0ef2481435c84232a66089c13f8d9905a23a6c235916685a3016423388031002203443f8f6d20e2380c2258f0a84ff37dc126834f068a1dec02584051cf6211478582692481043e0018efa811301b403f40538efe1de4afb40098a0e5b52001c0031c2637dc12680091db2014c712943701123b8c2e990c9021e37346d38ee70d4617dc46b923504fe4abc6ff427f80c23f32087c09d0112093400480531c4a01440018df704fe089c11894691dcd022600480031c261dfc3bc85c301123b9c087865884ff3b641a7833d1dc61aa477b8153194e5a9463c86ad0489054e271840880a7000c0048e130efe1de40298ee70b8e1964b5286ad1ded014e075800300123b647098df7049a1dfc3be87790ef6067431280891dc6174c2d586a30bee235c02989fb194e1b0c13f82d1249e3bcc0a98e9684ff13d428185da80a700240448ee30b56174c6fb80031db21a8c2fb88d710fe03ac3be877b08121034029858b04fe3bcc1e18e972406137490743c381d64d5c5478e170266392213fc00901123b8c2d585d31bee000c76c86a30bee235c709824d0a0e13f43bc877b02a65a947028e9680a70224001840d009610240048ee30b56174c6fb8ed90d4617dc46b92350c4a384c126877f0efa0cf43bc877b0696070c0298ef3118e3924b5281531d2e493c2f58a0b28765a6c3644153a46a21fc1dc8197240623b438787150fce33043148cb280a700240448ee30b56000c76c877f0efa06740a985a70bda17a474b80531dd5054e0018089081200247718ed90d4618941268a0b0e921b22044c0031bee09340ce85c301121dfc3be89fb0b4e178cb5240898b86000c0048ed9049a1dfc3be819d0d4e0222087cef70d625a92044c60f141648aa004c0031c2637dc126877f0efa067408781530b8600242138ca1140248aa004c153021e16d4044804301d6000c6fb824d001253a4986875d11063afc91a813d1b3a012c20382ff0e9a39444638f28801303ac0044153811203ac27a85030bb6043c2da80890086000c70983b91bee09343bf877d0ef21dec0ce815304fe3c7c2138cb1140227f465983c7195e189c2d388830d32173443f8f4b0fce493c2f48ea51ea61c34901427f8ba6043c0448df70d4a4cba0a9c0891bee1a540a98695021e16d404480430006384c6fb824d0efa067478f8427194228041e3840d110e012c47281c1044e4c5c7448f4a821f02240018e131bee1dfc3bc810f1e46171c32c8695079e3c7c0a9c5d3265d043e04480eb29d2022407580031c2637dc12684f50a06127c2ba84fd0a0e11440ce877d049a37dc2e484e309c227ec6528e89268502260018e131bee093427a8503021e50dc24b8401011210a42ba40898802093408794370a0613d424b80031c2637dc2c4824d04fe37dc0448da71bba174c8eb815281133d1c2e9808884ff0934a1b85f30bfa0f0c13f8da70b723d722fed3971bee093427e83450ef60d2c281840727de32ac970874d098e01a417d8ca302fe324462687151ccd09fe6fb824d0786369c13f8da88be737dc1268589884e15d2200c24d021e50dc28184f5092e000c7098df71e4e16e4200827f1b3915d62718ca0895718a48ab440188020934a1b80511bee12ac94b8f1e89573c8c79385b90ba63d9c46c91ad0956375403f801d261112ae01f8dfa88030934a1b8f270b721dfc3bc85c70cb20f3c78f84011e4a1ab479644019bee09344848e9f00da4f6a1e7c6b71e590f0e2e18df70efe1de46bc8de1007219643558eb91bc9054e7328ddc821f000c7168e1309ea140c24f94e90b921d64719877f0ef2174c0878dbf1cda1a5435186591c6d043e2d78df7049a369c71b8427271e4b1a044d1d71cc9000e001808909924922044c00309924952001cdf7049a000c0448153079e100476f8ec11e7e16b42e9926711b2235c8d6887f246a47841e18e311b42043c750905f27ea3952087c06720ea074c4768e55058e128c0874401879e054c6fb8401080612ac6dc85d324ce235c91a83c31ded12ae2008403079e000c3a48ef305ba36d2200c3cf000611746fb824d0ef21dec200856b195232ac65285110a66154c46088c312364584a2587a90f4a3274192878d0d2e)))) (q (q (ReplayFast.packedGroup 6 0xf6478a8f170a1503160d685770aea031422e857110260f6c78a4577835a1e9c22e8571101e0f6c78b4575877e0f0435885770acf159c2b4c5610a1506b61df83c10aea11740d685770ad2158c3d380c50a1506b62b7855f0aca3bdc77a917c807f176c01f88870fe613242bb83d1100206b41f683f9219e081410181fd214a45a4842888d0ea6112486990d5053e0b3c46384650bf9231e5338a7f2d5e0a24aff488d807e221c3f988010bb606b41f683f90c22433a0d6c3d121960fcc87e8205040642bc22c90cb07e643f426485770ea611248809103053e1b340d648018bb60f44264857707c20f6c1f390db040a07f4853908700ce1d4c22490e121c61b3492f82cf109622d47fa43d187a224123f9c5db111a20041f883d907de24343f988c6921b22342ed880107b20fc41eb8023003602047d44801911a00fc400897692130fdca5048018ab6230c41291611002303c60e809d0c4a11044b3488d807e176c1eb888d21b2432c87288831f3a0fac3af90da911b176c1eb888d1212433c1fe88831f35242644690cd0ebe435a446c5db07ae0f9444688831f4922362ed83e307ca0f5c44688831f4122362ed875f07ca1fcc7cf48878bb60f5c011801b010a00fc2ed888d110e241645f8f9b07c23e7245fc3ed07b63e9a443c8bf1f623e747db8fa707ba221a45fc8bf07b20fbc7d488c79f5e1d7c7d548bf9f4a3e7c7cd83e30ebe3e82446c03f0bb6282444688c307a2156c1f883e507fa435c866875f219d0f461fa83d0911b20948b0888d181e307404e862508822802446c5db0e1e20041e890e521960fac86c88878ebe3eca2fdc5fb29851fce1eb8882807f00fc4bb44f7ad9e191a01fc45d007e13dc2e6c8c30b5720948b094c3181e419c60e80eb013a1b742d544f78ab613243f9403f8bb60f5c23e845d007e259c2ed8519100213da01fc45d0bb6146401f84f79186156c2ac84cb0a6625bca41898a807f176c1eb88250b9a13d427b8883007e52c44a648838046006c040403fa2c230744128c0f0bb6008c00d91e921ae3e941f590f30d6643e4118893d007e45c49c3908a9103230c2ad48578332066c428485586d6431a424c51910ea3072422c56d0ade157c2b28f2b1e5a45f2409cf190ae23d02407ce6f1e85203620586bb0811176e4af880d09be176a406c44b12ed200e1b58289061e37aa3f9c3c1237217cc3d146a78dba4942351c3c110ad17de14295f088971a9c4af85f70d461fcc2ad84c908d6112a3f9c5f70d46257c461882522c2303c60e809d0c4a3be22fbc5f70fe6230c400c82522c2303c2168c1c8fe71a9c28c855b0ab2132429985310a5e0f044b784bd0e4a262a3f2c02300361f6620584090f0b185403f47838782278442b89e88d471a9c28c86a30ab214bc3ec46a38d46257a2fbc5f70d4e1e144af84730aea11ac4bb87830a321a8c3ecc3c10ab6156426485310a662b0442b8ad28f071e0c4bf47a38a461baa2fbc4ef12be0f0427185f70dd51e16353857512be0f0487290cb0f0a138c86c84090e8e438c25287a1a5262b523c2c6a721ca15d44af851902ba1e142ac86a39186138c3514785878214bc29a85310a661e144f089e909ba215a3c2c3bf08a605dc3c284dd15ca1f1c0c94785a98225ba3c1c3690a324314753862b09d621d23b9c813019115d63b985710ace15d23b9d0e51db23b5c358475d8ade4392353c95f09c61a9a365c38707591a9e22e84090c1e1a9c22e84090bb617f622e83690f02167c2cc8591005a008c00d85a300522ba42258659158617f4753862b122e43dc87487fb0ec2530c0a090aa8d63158c2b4917c8d4f1b2c35386b08d9714bc365853508ba53041df893302ee114a365c53112dd1ac622e84090a32155c358860f08961b2c2668ac08d97118c2668ad88d631ac4365470f86d21b8e4129161277a303a365c45d08120f04225860f25261c94569846315ed1ac622e86a30d611aee309807e8d63247c1df83c12526362ca1946a791861a8e41291611dc2530a2fec429084e28ba2fdd1951839176e1e0851b0bb617de24c85f38dba03ac92845db87825bea2e6c3c1104a4584a61906701d61b7424f45ab8c4a552a2c4c09d145d15d677a8ef70ac245f2225c3bf0782148c24b8fc308761b74312809d1e09101e2668ab088030dbc0c095c913ae488453a43d187f60fa486543cf88f210221e3c58b0b2a19721e1c1630172089c48641ad8b7601140d6933885a3406409e90a884ff0d9c31685110f1909ee30d95bf0cb1093628f87d883db1ca425e406386d2461460e40599e0e12940314053862647ba01fc05904f5000e0f68077007e117470980031bee093476a8053081a09fc7838da71ba210a4650427f80063b54029803f08ba07b403b840d1c2637dc12684271941014e0f680031daa00e403b803f08ba384c6fb877f0efa06742e180531e0e16d421383c7110e239413f822705663c2c2f185a7155a3c5c3af840a85671a6498b427f80063b5401f80531e0e109c0f680391bee16d41e3888310fe170c1db824d0efe1df40ce8f61261e006c2d385e50bce09fc7898e9b1e1e4bec1598eba80a7000c01f845d1c26014c35b8f1683db000c1268d99009601fc01f845d0a0e13f442a410fa5c2127a01fc1ed021e000c781803f0ec23c5a13fc5cd0bc617942f38f0b1e26) (q (ReplayFast.packedGroup 6 0xe4c37289770f0605d405f8913078205cc08296c5138a2a7cb668ad8938b102430a840b0dca25dc3c18dfd13b6008c1df932508751f9612989d7081218544e244018dca25dc56087831b9a094c3f28abb1b7e275c1c9946d1cfe248c2888513106a2ae44d487d308012b061df854d01ae114a4edc6e512ee14cc1e089db072605cc08296c51b462b02704c59f0b220efcaa8843b088214a432d4e039ae239fc1c989328dd7149c3754dfb9bf625fa6e6ce032b4237347018e058302176a701cdcd197e149cb344dff827a40226fdc46312cd37de1ae8ea69bcb144c2aa4dd5ad9a457ca6d4dd18a225bda0d5c36b035514362868d7102aa45f26e6c54b0ef615440c5888b2485370622e89118a96008c1df8029122211426dfc97f08ca257a63ed0c308c631f26d8cdb11f660f741f58f9c9b63432c48490fc9b5b0efc35986ab2ced36a61d4818c9b4f1334085966c9b3f486c1d64d9dace2230a6cbc37b0c9a57626c9c8d11ca532fe0ab8cbe9b170ea4b344caf81fe32ba6b9c3a704dd26466b989909b0b008c1df80290a9619fc22d8f8d1dfa03626c0c5110a1e2b322aac5551afb46a4a584d7982aa14ac8be4d75871e5bca6b9c1ad13cd35c6289850f135d358e3eb960a99d31bec3e98e06997f1deca724cbd8c9a387a446c529111921b63bd886c99770c2c1d647578ec61d5c24b4cb58c9a19f2657c3c10a4e5aaa649c3c12c8d05ae1be816a989b0c3c9e14a7f86d61c0453f4be786d629fa577c377057d2bb63bc81550a5a45f2574ccd11c952b568c1815e958b43942168fe094ff0a2418782be94eb26bc4dd859f0b22006c01480bb0cc2265ca2b8635122e43dc7f488a10852156a52fc35d2735284e144830f141b0e5417b4881835a2b342cf8591003600a405d8661146e02843238fd51fd2209421388809417183c3644a09863e06bc1604a07a352156a2dcc9a9155a0284515433b87225aca062c5b922fa0cec3cc86eb02aa222c06284df0ce127de1c38d828b731bac77b85b900063a4478b84e313ee27f49eb8a5f235a0a7c46c8ed10eca4a347aa49fd9e2e27ee011801b01020b224fbc0031d220cf41a58295057a1d947398f5493c30efc1e08f731eea142a486c1050e12130a3c1c52f0a6614d42988782920b512c38487a691ab1a0c73f8391148122361df947e910f080c0e14797926651b44c54785835a2702372c6e508e2102c3cb802300361e12003caad156a167c2c883bf07822ae432c862b000e3d8c285486b8046006c93480568f472b4ca2b8a388f2f1b9438cc47108111c5e0018e851e8e3d64a138de08dcb094c4af46a38a3e1484338cab9035a26a22fec5fd159218d451945fd8c5618b451845df8a7a12fa2edc92d0acf06b44c244cb872e48fa1e8c3d107b60f9c87943d1a1ae0fcc88a430d845e2332158c22f05610b461d0952e84a7006c1eb802301020f5c2cc859107a21a8c4008253110e185a129c3d10d46200444386a3100224343cb86710ea61d1c129879f099607dc2ed830d05a1132e26586a30bfa4434885908f0d9a4bec16785df0acd17f61ef90ed21d642242ee86cd25f60b3c2b3d5f310950c363cf879709961a8c0168023061a0f7c87690eb20c21774366803727d620e447e87170e3212b4163812b20750c362fe829509961a8c866910d221641a401c85b90d9a4de49f542538d46200433887470ea624343cb84cb0ace094c01c83df221a442c2dc86cd061a423c0fb89e120d10c3688586cd25f60b3c09e88471096407447a886b0bfa0a54372830d0f020ea43f145fd805a006c1e085fc84a71a8c40087470ea61e5c2658e2f04a600b4011801b0782433487690eb0f4641849c3908911aa04f425184ad203240ec0958127073e47b42fe47a389961a8c400874721da1d4c87586cd13ee1e5a168c6a30f2e04f426582d107be40723cbc4cb0d4642c41ef90a889971a8c400856707ae167c2cc859107d20fd44828617121a1e5c33884490ea6435486984cb101e1e8c32c888d21a1132e36683f507d2132c46a908503ee41744fbc0370b7627869f5829f26f1243635188010ec219c2482c6a307a22004443c6bd0ce12006b4783e907fe0fd486746a387a21a8c33886bd2d222004409c3db07ce3e82407c6f9110d17f624b852702050f461e885fc8d47204c3519693101e3ee2463c54b114d1a8e40986a307b60fcc4078faa911b167c2cc85910b462ba4562862b15d9204e35185670b3e16642c885a3102622341ed84cb15d21e8c4438ac50cb22bb43158fac911b1e8c1eb85fd0ace11f2443c3c12c75204e2c888872d263ee42cf83c10f46125c27785250cb23eec40987a0910f1a8c2cf859107820f6c44387a3092e149432c87a11f59221e35183db07e63eac1e0849709de204e22484bc901f1d4c33847a787824a4a3d0cac115b218ac56f46a39f3e3e6c1f38fa10ace11247d184a509a20f043d045db8a961a8a2b3c2530bb60f443d383db07d2364c2b348019f361fce1f98faa8f4f176c1e882530f4e365c2b347a78bb60f441298e2f0acd1ac64bf89850c5a24f22edc2530bb617f42b3c3bf0782159a2fec5fd1f3e3ea41ec8fb08bfb17f41f283f1219917f686c83df21f5176e7178d9e8aef0f04b6f45758a3a52922afc619235506b62ed803f018b06b41df83c1018a21142b7855f0aca) (ReplayFast.packedGroup 6 0x4bc0c08d85121e246c1588a39155209cc9858a528563001c332853305571eac1c383910d0629020eac35d06ce28a2097c0071b0a19944e089bb132e14cc28883670d061e344cd890f0722507a01fc00708ba22342a8803f1309001e00381d5025e0aac2948cbf1b810aae2b3812f000e1dec158854f05550ac60038dc103a904be09789771bf60752155cd79125909961ee8fc084c317f45798a370c5e2b32100c9ed140222f450841d58802211470f800683a308741d2877b0b3e1644016801b0b460db44358245047e0d4c31286590fca590c79081c282cf1f04468412f800e10042b689110aca32fa02dd5a10319001e33284010b3e16643498167000e2b044c589330726016c4bb8797124620d445084c90ab6368c6df84dd12dd016e5608933005a008c00d853f0a3a15d427284db0c4a257c040896f024e042c018917d228a3932003c5990b3e1a4c0b38401077e113c02d853f08a60994003802300361394040895f12fe259c2308db0800f21ac2cc85910046006c00383d70c2e1d940408207000604ba003c56f09ca1a8c00341cf80060902097c56522f9016e22781670b32167c34984010cca016c3af89770b3e164432c8ac1099237ec7968f2b0ab62ac40c8821d0b22006c1cb836d0766090415582010385016e4bb8dfb00b502164408a7480b70214227859f0b2219642cc869302ce2b041258401025e1f8c3a487550ec6074402d9095225a43f485c85e100ce47fc16781d5112d016e125927f00b6432c88190af211a16bc1678fd1248e073a0e8c5990b3e1a4c1cb844f12ee36042c8865902ce2b0420084c90cca00b4011801b077e168c132826108a6002427f852f0aa62ac41b6824106a61fa40d796510525016e70c909b2102421c84c85af0d9a3f1c8078e65079a016c03284a31f22383c816412fa1ca441489791370b5e0744097909c83a3174c1328ffd00c21a94969412f9c324412042c44f12ee167c2c8865902ce1434158867102ce113c20087490eaa1d8c04290e121b6438c36685ad2196174c2cf85910cb243741da812e810b059c2cf8591089e19641da8085220643f487f91010b5e1744366812f8d4a249c5648af3095617d2042c1671b620f5c011801b07ba44b485c912b0d9a02142cf8591089e19640b391290b321a4c560824b005a008c1df81d1212a09940eb96e10f4204bc256904883a31774016802300ce0744167884b109a22d444a871b07aa128c09390488ce3439488283dd225d0ac61eb81670b32167c349824b0802164430b874d0ebe43948829139226e0f7c2ee8fb703fa080c84e845900ce0ac40e8450d88ca117c564444f8b3e1664286853f12ee113c2a2852f09fe13bc34981671582100433286710fa60642338c4c90b3e1644449959f06f60df432e8d710f2a1d0c33848938ef2167c2cc8591005a008c2d1839706e251c432e821d06a60ecc13382e12c8607ba338c5571182457448d889315ee2b4c33884632209224eb59946d1c2d19c657b8aa915a627a4572855d08c612b489c450d8b32167c34981670ef221ac8be851f15da2b040c54167880215b422384011326059c1eb888308fa14346bc897708ba13241df83c10ab623043c294951322055c444450d880214a48be8a4b285636f44494167932625dc223845d080213240b3847d1af219c42ad8529118245f40ab89d682cf264c2cf8599088e1a4c200866508d6059c235897708ba13242cf85910ab62304461891b22c2143432c89af02aa06041b7917d156205948c649af8f0a159c29987ab136a26bc4dd83251d4d14364458e2a82cf264c4bb844708ba16642cf869308021324332855b1182230c48d916102ce2bb40c9416792ee143422e859f0b2219640c98e1102aa45f40b28167231a1e8c2fe85330f560c943c6499392ee111c22e859f080219942c88779067a0d3c00189930fc627ec0c989db0a1a1964709499392ee27f43af89931c1b0f5c4418e28932725dc4fe875f07621de44c9847d13b619c24c9c77900061174201846b042238342b3899293fb1de4264859f0b2227f44fd867108d619642b38a9f14e927ee78b83d713f527f622e8e0d08d627f44ed4e0d8ef2167c2c886591c1938a6179911a93af0efc55d949513ad385e1c389d28a1b14343bc8d80938b1de471544018dca10044e281929c2b0d94118816088033854200825323f9385670a880f0acd38562cc859f1c521a4c1cb89c50dca25dc6b8840108ba19944da89af138214cc73f8e15064a57348628e17137538ae292917c9c531b9470fcdcd12ed385e1b883970dca25dc6b8802d004614cc2ac88c112361e9438487a72b9604aa70ac6e512ee117470147858f0a2bf24e2c40102aa111c92186e512ee10044e2844715da1994129859f13b636042c8865908ba0cf41a780031c1a1f8c709cf631c2209042fe4e11954a5a9c57e4e0d9b02060454f8ab10ab22b66299853513d12ac646088c3123645844e3946d0f462bf254fc003069e0cf412049db95da11742358d79156a2ae455d833d069e000c2998c7f145602c411f49c58ef60554200844724851f961b887c107651e0e1df852b016210ea200c6e512ee094c332859f0b3237343498ac108021e0c55d84090c2a285a3c1c7e50dca25dc3c18253078251b41c98923106a22840b981052d8a27146d18ab0938b))) (q (q (ReplayFast.packedGroup 6 0x8063ee86c48383189400382612cb65bc202cc59f0b22006c01483d700b2080432e82ab081a0ff422c81c103ea02dc20084ab0816436c1e78fda8957001c7ef82310955102e34b897e8803001c87f913121ba44a4b41909687fb167c2c882010cba01641fe840b080112ae00390df003600a4518842d016e3f7a227d27908a9102e3e983fd855610242cf85910402197402c826107fa43fc86e91290ec61d5485d844f22650aae2cf85910402197402c83d70556102c4858459095609841fe90dd0ec21d4c85d8169226512ae02c82010556102c48584590b3e164432e87d30803006c014948d226e02ec56284011fc10aae2cf85910402197402c80070ebe0aac1fec59f0b2219741309136840304bc10087d707fa006c02c85910c26070422c801b005202eca688fe08557596ca38420185560164205840d0992184c01f89771b0a08021fec03f12ee361402c8d630556102c20684c90c2608021e7c5b511a50aae00d80230d7604ba100c2010a66285a02cc00708aa02fc1df84510a9a152c2978059099200fc4bb8dfb12660f3c6b18d8105550f3e01f818a855733142ab839311862bf48b087a2825f001c2cf85910d8e1b0c3eb866080b3102c204803f12ee008c00d86bb1bf500e600380392d49010e01183cf0816184c99240398ef21dec01f812f0072094c4bb805908ba11ac5158ab900862aea02cc779025e167c2c8865b00b200e4129800709de098438b412f88e611bc01c82530ef22ae451580590b3e164433084ef155a18d428640c592ce261431a893c80b31de42cf85910556196c097803909fa0f0406287470c2a12f423582611e6a016450240c5867a13f41a284f5018a1d6c1d942ab88e604be22e803904a6000c3bc877b14562ae455d812f0d7a1ae4748822f1ec504be01f8977008714cc63f8ab4807313f427a80390ebe1d64062403985560ff43bc859f0b2200e4237865a80730aac21183fd095638342118003000e00e47758e751dc61a5c1178a3308f228aa01cc003000e010c01c8f0b1cf21a5c2e7812e808716d40018f4b1d021a6c71a822f0abd00e601185d30b6a1a9409793b1000600e40218d892c2a3872255c003000e3c1c7ac8e851dce3d1c34f85d9008a16f41ee93b085570ff4255859f0ef2164433084ef0aca159c2ba82ab0806220a155c0030ef20844155457587fa12ac003859f0ef21644330856707621b022b3c33d068a1af43b283b28acb143435e8f628a1b3b9c78380071e8e0f7438b44ef803600a405b44ab8b3e1de42c88661000609847838e851dce3d8c3af87630eaa3d1c7638f5d089f0a7c739444b8a220d9c223c7f70f1910061198a3087fb001cb5241cf869e073a1e4c3e307fa3e6a062c0c513c10aae5008a110c6a27b2003c00704cb25dc01fc4e10dc9001e003803f04ca143c6c0844b1525099600382aa810b0df43e7959e800f02141e48533007e001c33282650802358c0c08d81088d10061328085079214cc01f86651ae2380c73f8559089e0e44460891b0a6610045278181035a266a227c1570a9a2712155c085079214cc1558558889702141e486650a660e1c3d589231142156c264880e888f5974200d46d2dba1eaa042c6650792001c01f89670d0625141c8850f010a5accb4e80230036132440643d5864253ca1e4c0071b0a262a042c0071b0a02144c542ab800e1994460891b05550216042803f000e1ad435783c908ba1994b5388d4810b021401f80070d6a1abc1e4845d1b0a19941e8898b1cfe0e344a943d186d631321e4cd81291a35c2042c0070d5e1ad404291f70752001c22e803f1b0a19946c08e1106ba5a9c3c28a6f06160f241d683830d06294a1e4c87910fa458445093710ab61b7426486ea810b00fc1e48d81000e1acc35a845d1b0a199404284c907a213341ea8401007e360400386b30d6a11746c28665088e11cc55d44478a6639fc2ac83251182230c48d91610f4a1e2c3849620880300fc6c0800708ba36143328afd154a26ec0c096c113cd0f56016801b0782057422581030f0a39fc56f8499071a13bc2bb8a84810b0f2422e8085056206b45354085807e0f246c08085133a0f5452d4085807e0f246c080070d6a11746c28665005a006c04281030a4e0f545528aa906c614cc2a988c322c21e2c36e844701890f5600386b508ba3614332818106de57242ad88c112360f54b7b89e9071a39fa1eaca8b28da273a042cd8108ba0f544e089a5010a39fc1b6838d2b92267a1eac45d0782149c649849f09ae1b741ea8aa51ab60d8c8a5878a87ab11740c08c6f07a90f2600386af0d6a47da158ca07296109963418006807f00fc21180070d2a0efc1588dad04ca59dc35690e5220a44bc33885d30b5e22949d888d700020f221eac5591182246c3cb42b1800e0ac444686b51b250ac601f80071b0a19941df87850a66099415885131cfe156419288c3104a05841dac09d24450ac613280071b0a1e14299803f0cca0efc4dd85111cfe156419288c322c21e343128fc284cb11bc00341d59f4a09947d7412f8b5e01149d8403f877e11747e1803f000e193c312845d111a36144c58985025e247c8b085110f1a0d9c49e412f8a66001c332946d0f560e4434189ca807f1174003888d0c4a193c01f812f03020ac44c2851103aa1e32158c45d000e2234312864f007e) (ReplayFast.packedGroup 6 0x3a440618db9006e1df43bd81431e861d0c7ba93eb107221fc71193e11cd601bc25b8e1b0e7a09742f48f6e87833acc76880c3059e3c5c16492a6821f04dc73540c39da20d3c27e83450696140c061806900da01ac70d82671d663c5c73582f704aa0b341e08f77098e12b468140c39da20d1427a834b0a06030c21384ef08921d343ac82f903fa043a277c0031d220a7c3ac8f748893109c06180031da20cf427a834b0a061d6415e810f000e1d347bb877f0696140c0fe922514aa3aca213c0c300063a447688f551e2e109c132c0031d220a7c14e82651ee9109e7398ef684cb125471e40c381863acc003819f1e86000c7488ed1067a0d141d9877f069e1df427e85031e2e101c1328427097a17b482f82f50b4e07f43b885c51eaa3d8c1208ef7045e39cc66b830519bd109e7a18f17080e099483b8f77094a582465142659e863b4409d8e6a81873d0c76882651cd63c5c20380c284cb3d0c132884d112a3c5c8ff840787b63bda1e0c003190233fc22493f8877f17a43be877b0e7a128c1e983e708923d52132cf170bc2480c7118e39058e092c4818e1a84a71d347bb41d1861637520adc48309a6125a097c007048a090404991c080af001c1ce821d051245d4939815b2dc61b9c017949f2b1500fe1a38339057500e6003809f00ad00a600b929c8047008c0148fd9084e3f4a014c42b085a4362011d1211fc610a4874401b85123f9a003c26503a224b427784c90dd613bc264800701fe324a003c4ef0992203c36e8dcd000e13bc26483c1099a006c5358afd15be0d5c1858533070e0eb443b891b007e512c4f3870924e1006e6e6800709de13242889371121e245c48c891b11421ff452f801b0a5e14cc09785771515006e00384ef0992094c011801b0ab2117401487d9080d00a66e689051315001e27784c903a200a44d284cd1b9a2a6455493b3101e1bac2998a5b154a1b741b185110f16243c48b915d1142156400383bf08ba00e422844ef89de00a44ac40398a8a153401c44ef89de37344c544ef83a20e1c49684ef130a14441ae8dd711961ff41d6830b195e2532277c1d1125a14cc0038aed010a25fc13b8279128a24f449b84ef2bbe156c4a988c122ba246c9108915126615244b744ef88ba32f43c18dfa8957144c6eb921b005907462a88029273d06b69d088c281770d5c65d403fa2ba246c2ae890d289500e60148aa913a6113c54c402d86b61b2a014c007005200b44c581ad1c0900b601f8977005a259c287802909de02ec4bf8039000e14cc2ac88c11236397c9fb8944835b153c02c402d805206044968157035a26143bc852929b100a649980bb12fe00e401f8977077e00a40e896a3125a06b44c286572cf6059c22e898b072600b20e8c029126602ec4bf8039007e25dc1df81550a5602c43c1886d087e11744c5865707262614288802d9b0e327c4a24029805a00fc4bb89670a1e02ec6fd89330072008c00d8029016a12ac06c81d11b0e262a255c03f12ee259c28780bb1bf625fc01c8007077e49d422d89450a960e3c64f898a816f0e4c6d184cd105d00b601f8977017637ec2868ad9000e167c2cc85910b46055401695eb2b4211546c0847d0ab22304461891b22c226142558caf016d12ae1b1878b0dba138c37540b7817600fc4bb84ab14cd00b605d803906da001c2cf85990b2200b4011801b0b460e5c10e80c5016e1f4c32c8a9f04820d4c3f495df19a20a4a286c03f1c3d13be05d803f12ee001c22e933b1bf5010e1ca804289770c3c8f644ab947629bc200c5331cbd09861c88c9e818b0e5c8cc40bb8046166401c836d0fba572405b91c9000e006c49b83210c221b1cad5820e816f00e41b695c9000e16641cb821d2b5e363a01cd5a1007101663e09186807300e42ed4043861e500201cc4012b42055401c852722fa006c01480b703023c2401f804304c200fc4bb8d810a5e010c22e855911864584239805909a2031405d426192ee3604297845d04c2152c2a285591182230c8ae9161138e12ac3c6836306ce2882255cafd15be113e1c98da28803568422781550072149c8be859f0b220efc32d843f02c6324c264803f12ee14bc200444f88de010a225c32128a9102e28896da88031ac405d43fd876208421e7c7dd0557183c3b7412f8a6614c4572408386e2571a02cca2b155a515c55c404380b2001c9e78059010604bc27180428383183c363412f800e596c02c93a90b3e1644097408380b2167c2c883bf01063824b3b812fab42196a041c08300b2001c00d802901664f3a041c059007235e429783bf2cee1894041825309924cc401f8977017724f42258984810700fc4bb8d8500b24cc401c83bf14562aec55c85330a220d9c0d689a92cee35e4312878d122e228428883c10aae132420387a709765b1202cc03f12ee0164b4e80590046006c0e080bb21fe43740978083055504be0e080bb21ba43fc0978059079e07f415543cf838202ec86e83cf08b216f4003913121fe425c03383fd20e2211c8ec93f1089e3f721fec1c10176437487f805905550f3e0e080bb21fe4374097805912160aae7da83df12bd02ee02c812f0b3e164432e86b70cc2358c05d825306e2001c3ac965b0f3102ee00d8029017616e47f0412f8b3e1644155812f0cb90aae0e0805921fe437489483dd12bd070631280070382)) (q (ReplayFast.packedGroup 6 0xc0e7820d19561de46548035099201041a7833d02e208fc63c806506ce18940e981e78ade32920e9c5110a66111a0b8c1710182069c00485f10006073c106877b19561de46548035099201042b7816303a632945f091710a2214cc91e41d3809a4a220b8c1a70be200240608003039e083401a8041067a0d2c0b841cf8182069c00480350be20104001833d069601a410492e102e30aec0e98c888013069c2f880c10006079c108800903d648cc2f58105039e1de46548041006a132428384fd045e02fc228856b194a14440b88177184508be0d385f10182000c0f38211001207ac91985eb148907ae0d385f10182000c0f38211001201043bf850709fa0d143bd834b02d201c422d84530d6a53320e9c75503a507a60bb942c839f073c0f3c041006a1d5403681e8839f0bcc0d34009800e07ac3bf877d039e493c8a08087006a0104001834b067a03043aa82bd034e17c40f385f10ade1d543bc877b045e002422e8e29195232ac6528ca706c614cc6f8422f8be2000c35685ca839f069c28184f5006a01043aa856f069e0d141368071039e02fc0f587790ef65a9422e80d705e632a46558ca518460e4c3ff41eb834e17c406080030422076401a80410eaa07a627a8503039f4bc424f4169a77e0bec0f4403584a6069c0b48edf000639f42d880351dfd05a612981cf034e0304020822f0b6205a475b8ed50ba64a3446c88d723b248d491492d9028638947248d95009201cc040416982d2099475d416982d216c41328f0f03d6236494c873f1e2509962d88035806a4a32117c0030a0e13f427a85031cea4d642e9800305ba4d2c6c4822f1c39094e48081a6839f069c12981cf04ca36841f38d9884cb0ffc1f58efe839f13d428184970182069c2f8800304a608343bc8ca900820d141a586dd0e7e0be464881cf0fb61f746528c9d0a220d7414f9370839f069c2f880c10006094c106877b19560d2c1a280410e7e0be4648838d0dba1de465381cf0fc632743bc8ca906ba0104283857104ca0a7e48c829d8ffa4e6a132d0672a0a1e245f08ca10c4a59da0e7c77b19561de465481a700820cf43ef8ca50a22099413f923918f218940e742658a66243c48b891b11421eac34e855884a7030400181a70be24e020d3c1a700821d7c020875324a907ee3bf87790b7e19620fcc3092a8d074e00181d31ce23a2c1508e1c83a738ec14f82a31c41069e060804100060cf41a58ec303a607e4104806d03f6094c15d93231c66000c740834f0a0e0cf427e84f50ef21dec2818ddd047e474c11681a719a633545f5883f028204cc28c88f91e6239642b78a8f199e3d4c29985571186458483385bb26c1094e0e9800303f20824117c06d25e107ee0e9800303f208240368e811d860a749788e3283f3021c0e9c0031d023b0c19e834b0422074c15e8f4f053e079e7148c8883a7369476187551d25043e01b922e8187595c43c40658006030c0328e84818708bc1168de08183010427a85030ead00d601a88d880cb08c46e2404180823d5478b80c300ca1d942038f4280cb01047aa8f17018601943a787651eee12947a1406580823d5478b80c303a603047b785d900ca225c427810f1d66019c838410f89fa140c8158107898e1d4425f406591da0f4c7598065205639aa060c00703a601047aa8f170186000c748877f0efa13f428185e3021e27e43ad85a71eea16a477b80c11c7a00d444888ed1d6640ac6468107098d043e001810f1d21074e0208f551e2e030c0018e911946043e0fd82051d6636e44768037112e202423340419e2e000c74885b1021e3d0c1f380411eee12941e6404183a63dbc78b810f1e86030c1f385d300063a442d887450bf23dd446c88d723b248d402092d9241638f47358e1b01c20ba4037888f02563acc251935725a236e20e9cf17021e3d0c1f385d301861df43bd81d31d6617ac0f382e726ae1d1439e8db91eea128c96892bf11d5079e003877f1e2e043c7a181d31d6617ac0cf85f1250e1d9a0e9c3e700063a442d8806703a63ddc94c92bf25ad074e03380031d220f9c2e985b11fa2074c46b82c7246a0efa087c0c30ea23c5c0878db907d6000c74885b11ee24a32087c0c303ce4d4c78b8eb300d6000c748810f1dee4c8c6f692f51ebd043e0878f1683cf3ddc78b84fd0a0639ac26384ad03ce3acc08788c883cf3c5c06181f91946043e1ee8ef681873b440618db9021e3d5478b80031d2216c401b83eb04c9043e76880c31b72043c0a18f42821f094c00381e7021e3b440018e91018636e401b877f0696140c3ac8f7527d620e443f92fb1d66067c2f3922503dd079e78b800703ce067c0618ed100063a443bf834f0efa0cf41a583c11eaa179c2d385c10b7e5a1c7ba82c91ec6090414f822f19910f060018e910b62030c6dc83eb1da200dc132d28d028604f446c8f431c7a47649f584951ee9079e1638ed100063a440618db9006e0d141a58eb304ca0be2087ced100063a440618db9006e043c16383c103ce3acc132cf172406211c8ec93eb02863dd47a1874104ca55647aa41e7821e000c74880c31b7200dc3bf877d03ba079c78b8999084e395c7aa44279da2000c74880c3067a0d2c2e096871eea0b2414f8c8887830d141a582f900e60bea087ced1018636e41e08073021d0f0678b8eb30bc20f047bb8ed10006) (ReplayFast.packedGroup 6 0x8741b583490dce0bcc1d98001057e0aec0d78753013e53740ce80570e7e0324a8481a90d221cfc332815509fe0d24282815706d601840328c29193632e476288311bd61f4c66041a989fe141425e856f1115019639f84ff0a0a055c0328c210e2a30943aa84bc819300c46d98f511e220fac2e992c70d4a236c13e40658cca13fc28293152af2041426380c908d2019464c40c9996e019637a856a80c32fa45e88bdf262a509408284c717c901361a58397043a0dac8c7917300c20134032408b81163e1c818813d200d022e0458f7d026e4042045c13302623e52026c39706d60ecc0008061047a0b0410e8f650b8a0d2c02685510116032493982f30156035c9d240c9847a0b042e28791231e49cc30d86ad10b2196422480b10315022e13682dd04cd01360308001072e0dac1d9804d011608f499a408baa9a01360308397069645cc1b5918f043a0134032d1590376013c2e7404d80c20e5c10e836b1eca0d2c8c7800124e60ecc11e82c10b8a019405880a9015e10dc32185ad05e6109ca6e82dd088e178c832840d099611245a2804d0ade1e6a032c00100c208f416085c500ca0e5c1a59173043a0dac93983b30cb2165430d96a105e6534c3a986d080cb018404e8397043a0dac7b2834b231e49cc1d987d70fc23a0c151927505e602ac057951b249a2f1c58986dd0c4a3c12030c34b22ea0e5c8b9821d06d6460411f81b900c216bc067951880c30dac10e823f072e0d2c9ef85c71eca463c2b5927500e20312000c21d06960dac1cb800123d65b8c1a9400186960e5c10e836b0766058c0009159055a0d4c0ab8f5a809b1d946114001872e0d2c312803122e60abc8ba821d06d63d948c7804d24e60bcc1d986ad047a058c113829504961d642b884371bea1d0405a92af07ae546404586910ad61a3c30686d10b524ff40c5876d02da1cf425181a907860184836906b1fda0194064800123ae4c342bd87f080cb205440c88f511ba0192030c3cd1fe2018499380c883531e0c1e690631fee06a4030877310711e0e86990cf20ba06a441f91d90f291d661a58625006245d41cb8163043a1d642c58655255e099c3c287828f372004b3788bf0f2f204c7cd47858eb216fc3c283970da2087432a92af04ce0764026840901011e5647c88d900c91e1610e83970eb2195495782670b7e162c1a58625006245d40b187830da2076427192f08f071d040f74765995632a4abc8be08eb30e5c1a58625006245cc1b5918f009a173a3abc98d22b626f21a5c34b06d6000ca32474d80061dfc3be82092b9e076c060474384da54f42244741803a004c05a40338a8a00ca16ac2d502e51cde28d91b309be140424c45558a6a144c26885548e6b195c7694703844a1c0a397c87701751c5e3dd95168de74ebc22a81050cca4c52375c4cd0aad1b96058939482e305c43da4025804a007c2dc46d38e6a1cbc06046bd899a372235dc37d0a5a03f4a4d46b3870e02ea358c21d014a033ca3546a38a821f341cd87b48d3b0d6c56a802c8d2f20948b095988d1b45742ae468b89064a4a343c3870d0b0d5c28c95d28cef11c494546718a7a4fea330d51102e519764129161298645e43c5465b8a82147c3da81710f6d08ee3458685018108e611c823b06a518ee2a5921e8c47487494946178126013400345fd8e0e53d22fcc7c527d117d61bd960300aa46bc32080c082e317a48d7861b02e117c63938de28bdb567cb738337066a48243d9867904a517ae3ed86110d8d177629d85d08bb7208c48785d88bab1464a7085d500c510ee056843a8bb3303c60e85d5813a189452445d18726457448d8d770f5602fc3328dde81cb14f49b24007800e03922e7c0071b9d16ee00395b28b73001cb3c45b5800e3d322d8c0070c4516be00393028b5b001c8a845a7800e484a2d1c007250d167e00395228b33001cb0f4591800e1ee22bbc0070de515d6003951e8ad7001ca964567800e1a1a2b2c0071d11157e003883a8a1b001ca4744fd800e4972277c0072995127e003927c88cf001c8ed4449800e46c2223c0070d19109e003914c880f001c82a43ff800e46ea1e9c0070da50f06003934e877f001c39b42f3800e332a174c0070fd50b9e0038de6813f001c04f42dd800e4c12167c00728990b260038e948547001c33b429f800e3a32140c007295d099600394b884a7001ca51422f800e18ea108c007237d07ae003942083cf001c9e441cf800e49920d3c0070f3505c6003920c8183001c2d3402f800e00ba006c00d0dd101962d693f324cd010618991ec806b012c4434009806a01043a480650182069c00485f1000608240b88087231105c606080030012069c2f88065041205c40438d8d07d63a6a0b8c041006a03040018009034e17c4032820906960d1417c8087039e05c46c883eb1d75073e06080030012069c2f88209010e01946da83eb1e2505c62ea856b000617c410484c9059e1d5486481710d2a1ad446f828082e3000c1a5833d057a1de43bd8c851932326c64b8c9506c61a940e940658012069c2f880c10006082401a804103ce1dec060800919561de4654803509920d141a585110a66155c460891b00ca1c2417c8c91122a135c65140658ef600246558533006a13243bc8ca90a22155c460891b00ca0d3c1a2963f0f4a56c464140658ef603040d380090be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f649c84270ef21dcc13e44279272067c0d0819d084e0e5c062877306da132c3bd8a9f047e16842c9819f0d06035c32c80b10ead109e4aa83ab927206840ce83a90f720c0c1d585a504fa24a41bc9695047e18940588981101e243c2d085930cb21f641818309084e28544fa957b1076270a2d2c7b906060ea40ae8745109616944c0484b861625223a2c19d0e891ee61d4819d0f720574425874586f632d43a2484b8f7205741d4883f824e064a3dcc3a90b42164c0d0819d04fa24a41bc9695047e02c432c87b90b42164c1d4827d12520de4b4a81a1033a08fc05886590fb218941ce83a3109620fc1ae89809097278c4ec89cd14be1454940887884fb09f44944845874a0d4a3acc35b0eb120fe0cf94db0ffe21e45678af922c21454b12483b8342470a407c019004200ac0d1819d004e1e24b1286dd0a22145415e82a915851ffe40794da84b335dc12c946c8f6f145ca704785860a0a14b174773872e1dca0bec021004e05f406c427d8f0a4d5413e47a789b2130a3b2c387070629423a2c019004e1d143db876501691e1647482a88e8b06840ce87a70f6e0dec11f46ad86b6145c0af469d8cd24c52180c6bd15290ab615681271b510ab64a4892906020ab434394b115c211ee41288c30d790ab6180894912521c9c3ff82ad11961af450142ad905a52c2093c12709a6260449482a90d3a0ab41b9829508f602cc3c2447b9252049c34e82a9055a0dcc23d83a90fb61eda23dc4f7075214f43db80b308f627fa34ec745024e24a44c082a906260c0c15485190a7a0d6c010851b09061c04a7a8697098203ac8e288790d3a1ab4ab78a868fd71b743f54745824e1d140adc51b02b51e164f889eb0b4b0dcc3c2412791c6049c7c68127074e16941d482a90ef6164c2cd81a302ae16d43db406186220182093c2a9024e0c0c1568373016624d23c2c1a3033a08ce15e85f30575049e154859b0b4a049c39e8313055a0dcc3c2819d12520aa44c0838706b6146441d4127855208cc18f8929024e0dcc50782a9130e0e1c41f41278552049c494896b0f0a0e1c1ad83ad10ee246c48a894e907f0d6c0d1819d0a321fd4780869c84670aa4093892906b60674156837304662b6c53d8ae10a320e0441dc7f5271a1a72119c2330f0b02cc50a4233870e0d6c0ce83ad10ee21e448d8825122a2a045118063181e08cc3c287db20b5049e0cf8313024e0bf2417c54128e920663849292902b1384157480f90ee457448d84388d171c94345480d86ba3ba43c547ff833e068c1d095fe8fef14d491047f5a2da0eb221ccd772a8651b2059c439084e0c0c3d38019004e255449c87ff0622253c3fa80b31252064c3fb870713011fd621387ff0622253c49c87a712aa10e436e880d1302297c43b887922ba4584b6d84e70a2248843fa892e901b1ffc38384388fff24e43d38439084e25244aa86dd06320aa44a78973070202ec43c916108161be44c047f78702018c6fc86251492258a3fac18312e51fc628885568fd703ac8b14439884e0c7c154831906061e9c4aa8939129e064c4b983810fd6260473b82790c4a18d44bd89630a4e10e23f5ce070f9e1eda3f4c7511a8110e60cf801900420674308820b010210e427184f28fcb00240df47d9874a1ee60cf81a11c8d05ae296816a8f6f255449c827912f51ece1b3862d08ca370a3d3c9350642109a3d1c8312a9d095e12c82571fe51e8626896f68f2b137c33b443988f210e23c2ca810c5a29f23c1d55d0f1d1dce0d081a306da5a54b4583528ecb195c1bd96948af70c84995409f862e027a093c19f004200ac0d181272a0e04aa157c53f0af5027e0cf80210056068c1ca809f055d1d6618286f5a2e255c236bc82522c217622e9c15d0311111e0b68188884f067c00c8021033a50f4ae742a980560064154818702060614223819f0042068c2e9812712921b5c4c689dd084e273418b8a0c884f03bc183810d084e401236bc1850fbe174c0c3898112d624a428c96f307260e2c4c385f1129d1b4628c96f28d4f1f7c282c4e10a3619da157c19f03462832154c9490a0a111c00c802b055e0d5c18586a703060c0408186ad0a3653d436e82a9137a2be4ab08a868553146ca7a86dd06160d5c26d86d1136e2a0407782850552217c43c802c8da30e1c241830b06ae1a1c1d6887922c24dc428a91b913551ab63e28d728d4f174c28242af8a0a0abc2e945f9871a4f1c9e245d389b614f4010802b27f61fd407242af8a0a120c28d844715420d8c26d80190056060c1808103134229c424d80ef055e0a1436e955f2985173e07786a68a0b252428289548b5f1c542fb45ad89c236da282c4470a0a060c4c0836312d6074449745a989c214fc50c4505888e26044948949031225543438505130d15ee3ed8a188a0b008401585f90f8a1b5c28c8e4f104a21e41b195d314be0e0c6ec8a3c8603067c0d1839f02421cb418044ff8a3625e2234c53d09b64c1a223c4e1292200ac00c81030df21272213c32113850f3637c94f487870d84ae9434b897a12fc384810524d90bce48c87fd01750b762a395ba855f0c1c1848a56855b068c0ce946484fb05543bc837d231d06e691682fc81931ce482b409fac660be2032c7230e3a094cb73406183ae47b2026d08316ae2d743158b5e8003092c1d48227009a5b8c1a5839724e6) (q (ReplayFast.packedGroup 6 0x234e07588d32a9e29b45f38a8891a704d409983b1077242c2464c3690fea0eb403186dd10f218944128ebd298603ac8b18ad70c562afa45fc5150c56510245ac5190a2a26b2452c62b183921263158848912f1dd41de83bb10ba510449195b6912b15044774893830e26c2448c3bd0772042c257488f8a924fea443c6dd22c2598a15dc44902fd025604a8f0905120dd4a9c86e7014a166204acf0901fe0a241ba831101f60aec0018ec9012a221c2cc9390911b55343839072910f0a2418880fb27da00ba027c21d066e0a3c120918d009e00ba441c39d03ae09a43ff834706064c6a1fbc3f721e60f7c88a43f787ee0fac86b4881a2ba246c12c487f882e0df42b286bb02aa14943bc850b0eae159c243849f28c121b60aa854d01ae1d5c2b3946090d70a24577464d8c9a1ef4a46485986da570a427ce4f283a17da426c3bb077a216a425c46d123920fe1ce947a90770da46e148138a46494483380eb122e503c9b544858a461be427984971f86121431f80c08603180c0d79159060231ec11086f1018101661cd83710a520162331c46d0cc5203e25484a5205d1f6602895828eb314fc236932084ab40bc81b84a52065073630d955680bf095402f81cc83db18740604027804e07b2178c02705e11d36013875880cb009c0324059804e01620d1c027034505f6013817c8c2f009c30b423b804e08ea369c0270da517d601385f4813f009c04f4057804e015a097c027025d001e01380068b77009c2dd43d3804e0f4a2d3c0271e65168e01385a68b3f009c2d14599804e167a2c8c0270b3115de01385908ad7009c2bb4567804e15aa2afc0270acd1436013855e89fb009c28644c1804e13f213ec02704f9127e013849e88cf009c2334449804e112212bc02704ad0eae01383aa877f009c1df42e9804e0ba2173c02705cd0b3e01382ce8593009c16442a3804e0a8a14fc027053d0a06013828084cb009c1324253804e094a117c027045d0846013821083d7009c0f541e7804e079a0d3c027034d030601380c0805f009c01740b38c4a4b92013c9350166089c013444589a636da213c48309a61302157c53d2ad908960d9867c83db168c3ec418f8906135c25f4019831e1a0c2a280190906135c13596bd27f5049624184d70a8a07b200cc4d700420062015c35d03f1008628d82ae8033006406780d5004208940c540218906135c29382110931006611286830906135c2a2802b004200642138125097d063e30886830f72063c3a583210d8e11d41128190831f1ee426b8683031e09ac0ec872d044a15149fd8483238a519c24c418f8c221ee411286830906135c2a2818f2bae1d1436386250e9a11d422280310a16149c0c5418f81aa033c30895cf0f721cfc0c787d98a4e0844a7a418f8fb61f74112818e8f73120c26b9292844b1a0c1d180d727ba1ee4059954104da076c11285a309ae1514279845a8f73376424184d70a8a5af4aa047998d8e186c36447739da618946e142f181a2032c017859f2c510236107804b0411017617882eb06a5004602e808d00211d9614794728eb3149437c87cf2dce191431c87990ece0cdc2ff920101811d5e24288888e8b0654ab945eda3ea0aba172c48329750b862b69104802f0df4b544013802e004c09540e985ca0b84074447b88f652c2032c7bb00ca1be42f6470386b621dc43c915d104a157409a815e8cb7404c0988f968ca305b49d6461382da17f62a8962a884f0e742134239800608e221dc52b087517c629285fc83a30d5c0e845b182ae4f622d2c3e9102516861f789088b370cfc7c74593860e56f21e6c5250799039626980e48aeb0db4ab14025802e009225dc39509751596294865084df0d0413741cb8f8a17c201ac5c30069065e0cb81ca89fb02ac27e434d869a3cf2164c39d059113be1ba92a4884f54f42ba43ff9e6e4ffa1e9c5650b610f062df961287570c4c1e043018b7e501203ac0d300e90ab61bd933684fb0e84277426f869e0ffa12bc7c307a5068e1b8839b00b10686241817189aa5b1202cc7c102e201620cfc7792c5906763dd959e82fb415c3488703077d049e2a895a10321040e1cd87c704dd02d66cf8556813f1efc32d4027927216842cd819f0342068c05a810306da5a54312803104fa009c32682a90d260ebc4a0817d04ae400c12a90a2804f0db4b4a8127004e06740c0809e833b061c0c08941129e2604497862502120e244b985110a6a05cc418894922c20d8c3c6402786da06840ce823f024e02c40d1819d004e0c74b61427d8342068c3bd839b06a5049e4c081a1033a0db411f809d2d2a18945178928820724e40d0819d02065a548ac837b06f225544a48127125206744c089730eb20ab44a74103816a24e44aa827d06fe0c04312864d0c9e067c00c8021033a26044b1893506ba14543c6810312321ff41d683030102081a13ec27d0603250413b897a85531de4b00427d8c4a19343278963006206840d1827d06a60de441f427d8ef600243b28103930224d41ae85150c261e34ae7891906063b9205ac3ab127200640d0802b033a009c13e815d084e164c5509171118616944168919183a419c31286dd0486456405a81030a460aa4a7a83011535169628c81a1033a303c727809d22fe295a2c9c24b0ee652cc7ad800907ae067c759857f1e2d109e3bc87730e89) (ReplayFast.packedGroup 6 0x53c46d81731d8a553c19888dd0a1e14440be89bf134626b44dc885b8a9601620bec173071e553c0be88d52b422bea0bec85b02f921c62a581a282fb2a8c5398a3f15220df42b2817c90b70dbc4b28951130615943e0827c903703ac07e80f70292041427e47e1951a2acc5559331156d1e26189886a896b0604498446993ca060455140f392ea008601080f312ad10c63df812c81e711a40c38989030a24c435187090f9a069c21880f3077a12d456e88ef021636ac1c7812d149912d6218896d0d461c2429c8775029e0ef41dc83bb021612d4456885b0a3224aa234c4690862008407983bd07721e245468a97134614dc0c189d10726042c26788eb1b451e26234881b07261f842348789086203cc085817310661fe4448818711d91f86234843111251e2621885370a7626c40c089de88d31e243ef95a109c205740c284691b6e22d2234c14d0eee0ef41dd84690a6e216c418844f12611e26010895688d325b4218c4d30042255c0c3890908621e243ef890b0fc226cc23a84688fc31f7c0c283bd0776053428b87e10eea25f449889890a760e4c437869f08ea208c48091268fc3145c0a68185077a0eec4c4898312fa24c43bb8e0b0faa14ec312889712751e260c2843112121f840a685171092108c1db83bd0776260c3c489311c161ddc29d862510e11f862188909103623f43f0889bab4226e23f0c14f076e0ef41dd87750a2a10bc44d886f0a76040c4df4431921203cc218845d12fa1f84234490ba9de25f2484c7df1b6e2592482d4c30a324e72480c135298523f6312862b1c1626e23c4c02101e625944958789086221244c148b5916a26e428b8aca91bb0ef41dc88dc8fd7458441294c30fd6419a213c53d084d176e2ee85da91eb1c1c80648ef95ba133c55b48ed9362133c4d348eba42212ba010c4e1004107ae34f84a91bdd008601081ea91bf1be424b48c98e5a1ee2331c0090a1507ae29f897d03d62594464898911be24c413b86631285238e29f866381ae198a46fc0f300120e1c0f589650bba21dc13c80bb1276252c47483731306297c46b827712a20c0c02b8942919307ac4b2846d0a3a138444a48bf8fa223422b9c7c90a8219fc23a965b0ae5225e0509412902b145c1e141eb8b1207ac4be45898a3620520f5c1eb029e162429d8897130605b4a4888e2912f0ef41dd88be8b13225c2c488c915f61f14096827714992326a4888c88b130edc1dd858891b714e444892112d9923260f5816d11c507ae0f588c9030624aa464c0f3076e0eec4ea8461119216244f248c983d652444c741eb81e610c40f588491306145c47489891296228e1c383c283d707ac44bc0f3086311844ae41eb83d60e9c1d28277139107ae4248517076e0eec4c1809f03d60dec1bb8897114610c4050893a912f0d6c3fe882d0c8e2894af38a1e90930edc1dd884883d707ac13c893a8de70e9404f458986ba14542c440f388e2137c44b80f31192279428f86f29193137c44b8543130621d628f87d10ae5204e14493cc8b1318ac43a8ea689e7204c36e8ebd09e618942c49222912f03cc49884df0a36150c2b98183125614640a688db11be26241c387db12fa225c29b896d1192120c18494bb12a1237e07989310a86137c28d88ee91b7255c0c288da91bb213445684ae91b703cc49848d98dba1e34469c6251d79206e0c28187131d1e264ab81a713111cde1be809e81e703cc28f84df0de71f4433b469f829e0ef41dd84ed106e05ca079c50502da0ef41dc80f30f8a2bec29d869f15ba042c3ef87db15462bc4b6681d1284a4c544198a69150619a43fc82890626293425a8279073a1c2451a91ed05f60eac37f8073005255fc68882c88d3f15c407987c515f6137c29d83930ba31bcc05f8175229220d43848923298e11c4157d2fd286503ce3e280f30a762622079c7df0f8a03cc223814f0eea0abc39b884d0a2a0e141ae85d111aa0b5441a830906161a7a2e8c10b0212041426f85d08d3f248c34f4737870a137c418922102e6368c08285d192da4aa44a842af91a6268c55383930eea053c1579161109a145407b80fd01fe2a4452c83630ba22a5c0858da3262a20d433289230fb62a7472f8a3f093e377a2e8c15b0dba058c3c4862525210abe1c985d081e71f144698775029e0ef41dd80f3154e0e4c157885b0ba3247c4188def02e6368c38481050f4e2a5a157c9a30a42137c28a87372956243cb1a8a9681e71f1407984df02da174415781888ba30e143ba814f077a0eec437885b10ee20c446b88d902e50abe28a8521070a1f1407984df103620d40b98da3020a236446b887712360abca5585d115c523661dc813b2039206e1c287c5124621f452f80bb0d3f206ca3683b70fb63a8c4f98a6514c61854350869f08ee436a40dca6d107a2a22079c8d30eea137c0a78585001e00142be80eb11b21f7c46a88311066457441a9161109a1fe443b89230a2a1cdc1ae838514be0b5405d814101e6224440d88fd0e36512c4df8a6d27662b8a39bc9a30e6e2a4423b91b9016212742808a270dba3f0c1b392ac91b304d426f83b707724332157cad1157e0abca2547378e6e2a4246bc35d29b5234e3ba84df029e0ef41dd851906d221bc42d882310ee243c41894c31c9e1e2c91080eb0dba234c46a810b0266536c8b18a9691ab553c0b98385154d))) (q (ReplayFast.packedGroup 6 0x3ac08a8533077a0eeca5688c30ab211743bb814d2782132442e89172b4255dc2ff8a7f14d24ef453145ff801603cc28985bb105a0c940b0838d0a660ef41dd94ad118615640a6877710ba245c54193bd14f10706079800b0a260ef41dd8777029a14cc9e084d1022a52b4461855910ba245c48f87ab038217fc55995a10d32307455b45ff838217fc1de83bb01e6002ca56891f0a661eac2898777029a16ec4168e4f11861af408a855910ba245c30b8699183a18ecad08adc8c77002c0798513029a0ef41dd94ad11861ddc29993c10ab21174264891f014d185e56b8a65158e17c6380952a838317fc1de83bb01e6002ca56891f0a661eac33287a90e12144c3bb814d2782134408a83a91186156422e885d122e1a543ee85f10dba419c0e087e08bff0ef41dd80f3001652b448f85330f521c242898777029a4f0426885bb105a393c08a885d122e17fc2f886dd20ce185cad08ab68c2f04541de83bb01e6002ca56891f0a661ea438485130eee05349e084c9079e0c744a545ff81e614cc0058513077a0eeca5688c30ab237f43bb814d27821af422e84c9123e029c56b45f181e6002c28983bd07761ddc0a68533278213442dd882d1c9e045426487dd0ed61d9c18e860f14b9045607985330016144c1de83bb295a230c2ac845d0eee05349e084c9123e04542f886bd152e120ca5d8a73071a029a2f8c0f30a66002c28983bd077652b43bb814d278216ec41688790be100361508e150019094e3e7876b0ede1b1437685ff04a504562dd882d077a0eec079800b295a21e42898777029a14cc9e081150be30d6c1c383ad0282455208ac0f30a66002c28983bd077652b4461855908ba1ddc0a693c1099220c448f89d128da04546bb954f1bde199454b80bf020a1c240f545bb801603cc289814d077a0eec3bb853309d913ee1cd854b0c7614343a287b4896b167c3b486072b02030224ac74d0c8a18e4242c7290e3e0302234c00b029a0ef41dd890488af0d6c089853905a910ee20b8edc885f120c2a784c68017008400589748773105c8dc846b090e10ec233921c876f00848f3434b8a920a040bf42f385e65892195c46b1f850abe2418033082e46e430b92228017002c49541eb89f6115a053c7ab0f52199438482ae802f029c056802e8017005c00581eb06562bec26484cd0d162b72195c4c906fa067426681ed15c507ae00b800b065607aa197c56508d61e74242432b899a13244b681ed86fa48643bc852702aa120c3dc812525be52fc38f81ec865356840b685ba83d714cc26481eb13ca06045518387099a2b7424193b30a9252ec5348a8306160a141a541eb83d6133456e41eb8992067e24187b9252a5b120bec4cd13bd051e18588d6802f002c00b84cd09922624345896c822b0ef41dd814f2142045200bc00b099a005a08ac39303d5005e4b6800b0992134400b84830a6614442ac88c112360eec1de877510de0cbc40c87a8802f055400b845d12ba25f403cc60f0811005e1db83b908c6259476a81be801705f4495889b01e6002c2888777112612d44ab8511077a0eec3bb853327820ca42ab88c322c21e2c46587fd065e360c2c2857d0af21fc452f92ff0dd1003e9988190801705f44b6800b2b42260a005c983113603cc495817d079a23540cf83870a661ddc1db83bd0776002c007850f0aa62304461886f113a10bc3128017092a3b6a007c55b119617c43fe80bb14c5002e1c380eb0016120c2f88a63061602ec43b887b12362084b5881490e1204142a284c68017143c22f85330eee11a42c2800f001600142be855713ee0cac462830910421c6c4838809103a01e408a814691ab226c079892b11aa2a44042850f06fa14cc1db83bb153a118c2a988c3113a569421748d58ef258b449545f181fe17c245ac1bf12c921c6296887091670e0405a489b82fa226c4c448ad95ba040c551489b92da225e39287b891270ef41dd814f0a6a4f023fcc48b023203d49bb46a189061be426b8496895f00840c94469877a0eec0a793c082fb05f4495432b877a0eec2ab84af11820cac194886e82fb03cc0be84690d42255c08688930ff214444c18155021a04143bc895112ca0e7c35d854d276a224644888888ff314c43fc48938a62143c4ab87f992a220f44a587f186ae0c2c25746a182fa11a42ddc021032112be1de83bb016a0cbc19893c088d3042c25a417d81e616ec0be83b9077a14c425787f9118a155c28886a108d20ee41de8531095e1fe446285570a221fc4498837d0ef214c41dc83bd095e1fe446285570a1e24840c08a91154e159444980851539224e200886d147d1fc623489310a9e068c4ab46a181e60ee41de8531095e1fe446285570a2216ec35087f11305224624384668fe30df40ce46a181e614c41dc83bd095e1fe446285570a2216ec49088b30ffa1a8457d8387122a02ec541883d14d11a86079853107720ef425787f9118a156c2dd892111661ff435080850fe11a864c483870d421eaa3f8caf5070e245405d8b93107a29922ddc17d07720ef429884af0ff2231444889a30fe226e42dd89bf1bae143c37c89ad201a5ba44ca8279136516ee29883b9077a12bc3fc88c50fe226e44c785570a1e16ec4d6489187720ef429884af0ff223144488556834714940d148918a22226a0bec3b9077a14c425788b3106e) (q (ReplayFast.packedGroup 6 0x4245c7417d86360a241e880430e7e392a088c09116da2f0c440890f10ee0e4c0888b111d9e2ecc28a817d173a0d741d6962526e22d0c18192b082fb2f0c0488b6d1d9e2ecc44088c10a760c740c38bbd0aae1564264845d08be2ea43ee83cf0c1e1b2492d86c70bd20b3a088c09116da2f0c440890f1046303c60e809d0c4a4d1c5a14091978608040be8b5901222efc13c8617173902460488b7f02fa2d641af81110c2e2e745a18587171e0c143ff81db04c905f60488b7f022232f45df84390af205f2048c11101222d6410d8bbf04f233a45ce421ba6b60442048c779022205548ba83bd171e2e749a88bbf06120242100cbc302222f041008b5906ce086c5df8279173a2d0c1b7839728f22e3ca93890f2b5e09fc2be421b96b204442ae8b9d16860d9c10d85878a760e4c18c8883263619941a387ab1af6248c05f88351aed15761cb836f2b862d0a115c28906224c6a100cbc1178604441158b7f06c608045df8439043a0e5c97c890f1d4e2ecc2ae81870a222ef2100cbc1178608ac5bf8363022208045ce821b2bc22d0a100c20102f908ae1de8b9d06ba04440aa83ab043707e45c741119622161c5ce822b1782086c5ac827902222efc19ad6e91765086e1158bc1066a086c3e78bbe8437086c5bf858708732e740488305168657845c74335845658e45e0421b84562f045888587173a086c5ac8279177e04445d982d38c965532088c3931bf2191c05081110606208cabd8b8e8437086c588422b9622161c5ce835b0a760e4c1158b59043a086c5bf95d10f56199416991932aca0cd401692f910ed0b4e1c9883110f235dc1d680bf060a09b41ce8b8e84572c442c38b9d06b60e4c3bb814f0b0a2d0c8ae891b0872075c5c792dd05a6307411584c48437086c5a145879622161c5e0861796860e5c04145bb88d22ef22c3c39706d255e45ac85852a4e2e3c18b957a8b0b1464411890f0b07385460e457d8fbe2ef22bcc3970a76087439a92f9176623046fe457781ee46e22aec397043a3b4c97c86252a1508062888363072e14ec10e92f91182243c2ac878d08ba1894341820089db56845e044af9b3a37f2234c16d27490ef618e800084370dcc10e95e1035e46045c7867d013a18945178bc10cae2ecc0888b9d06360002088c51707261edc6ed96968123092c1c2827916862d64af0821d171e02445bf81af2302027408883730cfa2c4431287b700c62ecc32b8bc0822309e45ac821d1686092caf08b8f01222dfc8c0853b01622ecc0fc922106ba45745e088c1043637f45de40918a761ddc1c2814f06ae0a14a9f94db05aa199c43b811122ba13140488d7684371f545df827716da2d0caf08b8f03f20d5c4748b7e8123024410d433186f20cc45e0864d07771bcc5df83b784ee2db2198c16d06622dfc0e587c5171e04a4084830920720c7c5a1433186ba1dd41c2816d03962e3c182828529b621dc8ae886302120b5c0b7825b038e02fca4396748653060c588417d830e2ef208ac831123e37bcaa78709020a010a079c185177900863ee95c8801b0db428a8bbd29ce2f0c2998c1d121e245c48d88a10ab2117422f8ba90fba57243078b8f0d8e0e34a28400b86b64e6a002c00b000a05742574005800a04544c4400580420014079800d020605f2006c0210992002cad0898306d21dd40798513029a0ef41dd800d065213b442e884d08d220b448b88c301d6303c833878d0ab2027436e862508ba4e144b2432980421324ad0898301e6002c29884d102062afc0b08aae80430454010898885bb13540b0c46b09e50086ad0898302c2002c0ae802103150586079800b0a260ef41dd8775029a4f04006877b0a62055c45a896c801b03cc00587cb12fa118c4244005801603cc2898535065216ec00288930aae1dd419888c1118659b48ae8825020a0edc551810b1c9e488456e8a6915061ce40214005800a1dd400640058b760ca407985350016144c0a683bd077613b442e8837122e058400286dd20ce0b747628a830e4e1bf4377857685bb002c0a683bb077a03cc289853510ba245c0b080050dba419c27688370b760ca456e85790aba041416e45798652002c0a683bb077a03cc289853510ba245c0b080050dba419c45685ba82c3002c0a680f30a6a144c42688c307760ef4276882d0b760ca4075846922aa1af44564005801603cc289853507760ef40a684ed106e0ca4002835b06c20da45518a6917ce48845414005800a002c0a683bb077a03cc289853510ba245c3128c1d001b0ca44c14005801603cc289853507760ef40a684ed105a058404e84c92d6e2134461855908ba217448b832923e2001460e8982800b002c07985130a6a0eec1de814d09da20b40b0884d11861564194842b15960014548800d071629e45f394b114c5003600580f30a2614d41dd83bd029a13b4416815f026a1a7a002c00b029a0eec1de80f30a2614d442e891720ce2134461855909da20b40b0842b02be1ff42c38585000a15f42bc8583070a00341d645bb865203cc29a81150016144c0a683bd07762bec3ba836908d213b442e884d112603ac4168917118613240b090670f1a156404e93bd0dba189422e938515a1086e10d938a838313240f5411581e6002c28985bb105a393c08a81c08bff1cb40214115801603cc28985bb105a0c940b0809d02be) (ReplayFast.packedGroup 6 0x1b0c33287ab123e24948b087fd2cc61b7463b80bb16fd093e307838706ba1444b1281d31cee243c26483031236512c384876d0e020bcc5bf417d800a0e1c1ae851112d21564b5388c11186232c336866b123645843fe8b432896598cb1283ad0d9a1b742d98625119e31dc47f8b7f060a1c6a04acbc10a2200340488b2b16b2037c5ce838704f22efc1398b6d261637645d9863505e639dc5bf8303061202545c740df801a02440c08b2a801b037c006817d0f822e743de8bbf01222cac1278b59040345ec1db417d978605f45df80df2d462c440488b2b02ae08045d984af1bfa118c5ac88c11236397c5b6821d0746376406b82a905c6094e07384cb0b360946039812a840305f406f800d0aa2093c5ac900d04024d7a127c17d177e080413c8b9c8403037c3e9800c82fb037c3e7800c81bf05f45df80df04022d640488b2b22f62db412782771739093e06f87c7001905f612980df84022d645888bc106d200342a88bc301be2efc3f190c5176615745b6824f077a2dfa06fcbc304022d645888bc106d21dd40a696a301222cac9ee8b6d072205f45d982ab173a0a6c22e845f0e1e2ea448f88791186183c3d587a9075a155c332870904a20c0c26486c30eda189436e8a2f183a4944212890f10de131436780df05960a5c240828685571f74006417d97860244595820116b24f745b6839116222f040be846f12360f3a129c7c3001908065e08b1109ee2ecc2bc8bc1162213dc5d9800d01222cac9858b6d0fba0bda006c0911656094c0068bc104022f0c29282ac8403094c0068bc111a22eccb5180911656055c1008bbf1bfa118c460891b1cbe2db410e83a30552376406b82ab05c72e748e896a6855715d4265807305c508060068bc11b2e094a006c00d178610e41008b9d05560ed613b8bbe85570244595800d08d10a6e1c18b1106d25a8c2ac88c3119645c43fe8b43075a06bcab28b7e84030244595800d17862c441b4857d176643146738bbe801b2c4412996a3001a2e7414d85590402230c4658b6d104a45843fe91932986419c016837305422dfa14dc00d173a2c441b484ed176643145df96a308be2ea4387891f10f2230ca25802d0aae1c2418184c9055508061c38b1106d21dd40a696a32d4e156412888c111862d0c262882522c245c40d794c320ce0a6c5bf400d8aa2094c588836909da2ecc8628bbf001a18941da845d08be080436443b58aa2094c588836d29e65a8c2ac88c3104a52c41da44ed8aa2161c5df855d16da064c12984ed0ae915765888401123e246c8b08417183a18942ae45878afa2e741c38253162205f448d87ab0cca52f22bec25301222cac1b68399076613b612783b5863a2dfa129cb1101222cac5ac84ed173a094c5e1857d176609cc2578b6d0d022efa129c4ed173a2d641da8bc12d462c441c3857d176637e432384af0606208c4128bbf1236230ca2587ab0ab2155c384866508ba1324129457d89da2e745ac840b16b20ed4b748bc089db2d6427683b5962213dc5d983b50af32efc3168c7f145e117404e9394876b024459583b508d3339c5e143b5962213dc5d9841708d22efc3168c7f145e11741da446981222cac58884f7176605f4237930b12362db41c883cf8f560eee332933a85ef09cc5ce424f96225a8ca588825118615642ab845d099213ca048c091049e1eec17b824f07760244296846887770f3c5ce82f7049e0dec04885bb0faa0eea234c7b10be90f3e0b68091049e069c0c5424f849e14d45de809108d22e742bc8bbf04ee0f3a2bcc24f0a6a2ef417b80910f9211d48da867f0e3a1ec416783d30c0e1afa234c2f706620242223c3690af10cc6ad18b42849f2f0417b809108d22ef41278331030e2e72127c24f177e2c441b48447106215e641291611d4e17645d944478122072c9108b8e849f093c2234469978205b42a8819108d21f1c04844698af22efc234851105ee15f446085591bfa11743728bb28afb02442a5915d2442517c5c74579849e19422aec511104623046078559013a11748f84439825a2db2205c279177d0f3e5b683718f8a04b217bcb5905ee2e740488279177e1f0c1b88b6d025a02421b8c2f7173a09cc5ac42f785ee2db4ac7809085ef093c5df826584ea2d62127d4e70121086e2968657082e02c421f42018c1e2ea20bec823121e303c3f78c1c82230dac1448deb022902465e1809116da14ec1c98777029e22040888b7f04022d6413a8273177e2e745a1821b17820dc43eb95ad171e0a14b0c817d0f45086e1af890f1182515c10d420184022e740488b6d1786220443b811116fe0e4c05d420181222db45e1824f1782576c5df86690401093e0888b7f01222db45e18881121e2304411853b07261ddc0a7836304ca2efca3786691d4e2d0c48f8923262a2ecc41a81051aee02fc127885105060a14adc8b8f16220e5418a8df3016244d417b80f703ba00bc0e7946a84cb0d8caba8b111d9e061c5d98bbd0a2a155c2ac878d2d7e117431287dd141504460488b6d1786220429d811116b209d41398bbf173a0994a7d8bc084cb243c460945706ce086e2c28bb3162211bc0c38bbd0a22102c2ab878d0dba1324469411181222db45e1811126a22efc13b8669173a080698a817dac620802088c09116da2f0c5e08111177e09dc3348b43173a4c54082817d0403)))) (q (q (ReplayFast.packedGroup 6 0x15240f884bc88e7151426e860f08e61b1c36496230cf60b3a1a2c34502aa120c26b8527024a4b7c20e881d8b3e125a394c4dd0a8a1ca2210c221005e108404d41cd8b8e09140e686588e53188c40e8455243a1ca4424d4b50d2521166148c1f04c2309a41bd27b00de130a40ec4f12d8a4a4c489872d2c9120669738484902708fc57385c7848a171c11f4809a5921a4c39a879c8db3140c36c83528fff141ca19409b805e038c04d47f18a4e135c24187b90e7e125a25fc4c70e9212fa02ec11b039e01723f7c75f0e8e179cb2784c28fcf0a14077960e8fc3118c13047b18f62127a1e9c12507a51f5e36e8c768f97120c26b94ba8f93182cafe47bd8f8635ca228c41708de114212ec25d213d01e623980788f6b0d741ad8b168f6305648bb417982f259a20dec1bd0b951e8e84982cd216d1e7611082448f1f1dec10e88448ee704cc8604757848a090c02881ce8eab01bc8e2474d8626204a0bcc55103224ecc0bc474381762e1239ac6550c860302391d417087d1c7626b888e841b0c7c10646fda04a413409990bc857f1d543b182be8def000ca114609827242da300c6010c1203020bccdf309ae1ee40bc86f285770e8c15d43f7a18240e409c8f9885030c241858d2482f30de40aa8119023e05e40bb828105de073c052943083ab0fdc0ea41ed89ae07b236dc21d0ded122624486da8def0de49e846f586ae579a379c4832d891bbea35802e81c70294071419f89ae067a376c7090f711b3e0e783528d7f08fc12185bf20510efe0e783be8d3f0c6ca794699807e5044160468b835e46041218791236d04c609890148cff04cc82840558a5a0152333d4910311039e07382668ad7077c1e9455f997a064a071c0ab005d015602a83a506fa05543bc95150f7615ac703948d0dda1bdc1e3855f080e47e407182932d5a05aa2b5c37d0f76381c9b6856b0dda199a02ac7bb00aa17d4b0186678abe1c8cb7546578e3a157a2bbc4870aed106e20d8598812305543bc80908ca7153443f46518a26143c60946418ca6190406040f5862206bc14480f51d91193618c94d681eb00fc9f6940b043e03d4017464b8c224f4a008c6cd0cda19ac00893168c7714442ac88b128ad08360d794470419185e34184750bd5176630887688bab336c0fc8c328b7716cc2d6c6e911f215722cdc77d23e5161e3be87568afb346c13c8cc6802323942be4005800a00420a8c00502a1065e00281968afb001444c4579800a233a2aec005115114be00287e68a1b087c2cc44ed870a0e0c61f417d8d921894173817c89770db401044818fbe16b2234c7c92571111e2b68fbe887315c42b690ee869b0e7c9da834d0b32141c1a794c8884b0c24a9f440b871217da1e7c21d06f20e8c0ab8e831eca5354151826d0e8603d4939828b0a0659aa1a6c599069a0efe20f94c8876f02c421d43b587060f0a19ac4031e5d0cc61b190c4865320948b08deb181e4b1460e42f78f8e0e640d542eb87320b8e3ee81aa85a30c247a242cb91b21e2a155d19311850a6e1448dea82230c3c088429781624692143c1d705a202fc90342658c1e3572127c36f004108ce02196cb097506ee167804e813f0dec04f417dab1a1e3a04ac54b0129037eb299220812b1ed438e850c812322449a4400d801a05f404880df16d902465df800d012a2e740488b2b22f60a1a06fc095173a00340be83b4801b037c5e08bc3001a14cc5de87d103750406383810108ce4d220ddc091165600345e18533177a037c5e08183162202545ce838709ce0f0ca628b7e81bf2f0c0dd8b1104662ecc0068533177a02545ce838701be018c3158589177d08ce0068533177a02545ce83870baa037e1818095173a037c5ac868706122dfc5a18b8f04030dcc0d78289046506ee0068bc30a662ef40488183165502560068091165602540c28bbd0a662f0c29781a2812b0244595818501222cac04a8181162102560068bbd0a662f0c5e08091165602548bd954516b213dc5d9409596da00345de85331786539c5df8265012a2ef2079c36d274e0c3c1df81bb236d0256006853306622f0a006c091165600345de80950a3e06145ce820117861efc1568b5901e6102a100c091165600345de832901222cac0068bbd030a2e741008bbf049e0a1e13c8b58849f00345de94430129080604a800d177a02445958185173a0e1c4748b7f0786145c19a409581222cac0068bbd06522f040068bbd012a2e7406f8b59049e2f0c1438bbf0122080459542878a320244595882f16da0e0c1e18b7f06d2072c12b8b8f03760c2437a424f81e62efc1c380df16b200345de80911656111c48f8e5f0f562db4332821b874646f2079c00d0b122ef206fc279177e13dc5d9809116564c2c9f3409581222cac079800d81222cac0068095049e037c1438b59052e2e7410d8bbe84a35794468421b870e055c10d8bb30a1e118cb538c9f0cca2db41d1821d1bb2035c154827105d6039e0738250852f1c5c5e1428781be2e74205824f812a02140064095812a2f0c5e080911656037c5ce835d02fa2efc8628bb32a8a0eda0bec0911f1a2caa059c51103a602ccb5940959782003404a80df173a0d740be8bbf218a2ecc13b8b6d043a14ac058877308ba4da20bec0df173a00340488b2b1d9e4f745d98b6d02fa117422f8ba90c1e0e1c5a1824f0c4a) (q (ReplayFast.packedGroup 6 0x9040558165089a54940e14107811600542a281790aa2222c1b683970766087493a84cb0d1e0e5c18e95af0db250ec08341bb843a06ea0d9cb9523262c22090c1210e7210ba045c179002a0ef40bc80150aa2022c3f8818a8117151406b962704361a3c344815709060e5c10e836d09ae167c24b84f5116901d69d9818a802b154403a8015031501d609284d7090605542938071103900560bc836d03660e641d9831d036600542398179002a12ec0bc8015036615441b683990766060426b83210116021c03a81bd109a16443a795d6837b0db41cc83b3064206f4303875b07a607743a79201068e19d20eec6ab0d7211520dec12509ae1e6431e81bd0d8107362688bb083732cccb7b8b96836705e43ee801481171514092808a835319a4b59418f97265bdc59740158aa2222c2a28179020600540918417024a22a48f14123968e2cdc5a08b4b01b3143c3f040978cd20cea045d233031d01c63bf953a802b05e400a836d06420ecc2a8834507a9011e5978b1f04c22cca00ac551002a011c03887e5076e062a038c8430029011e00a8033008d01765e58b3128de2f3a023c5450012005402394610bd206a40df40478aa205e400a8103082e0db44678809291100e658280ef16c500560bc836d0aa2022c0238315024600540d980d900e2025c01c800305da01748ea40d9ab2e01a406c8097007223640c541b38116048c0bc836d001206cc03880d9012e00e404c85512c3a062a0d9c12302f2011c18a81b303d24b520d9c0090116048c00a8179008e0c541ca8551041e1d1c17c82fd0692079c44780992c39048e0bc836d008e0c541ca8551024606e403e807b11161d940d981f5047e0d1c1a7805d0e5a0bea0d9c36d062a0e5403d876500fa0a440ee81b3039a1cec17c8fef051e1bba0e6c545052207c406082210399077610482430d7e181432041b9824605e41b68047062a0e542a881b903be07740fa81eb04f64c8c12f886e84f711f4941845483d7048c0dc80470e7207740bc836d062a0e540f582fb068e237404041eb82f20db42a888da8373154423e812302f2011c18a81eb0096115413d873b03710a4639995e284f7011c0bc83150aa207ac0d9827b0a8a11f4349862108a509ee2a291cb0e6208ea0f5c36d062a08243a38fef05fa235411f412382f2011c0f5812284bf08fc121834711a61e4432082f5091107ae30a81ea840f4ee414841eb862a135444941238aa211f4023812302f20db418a8395040e459c08187470fa61d7c35f88d511a209ec0f5420780121544023812303ba077c0bc836d062a0e5404583fd036606c401c805d11a6151c1a980c1051e10840c5412382f2011c18a8207041e06c409141f183e21ccc06086410f3907c6af18fef11d9048e0bc83950aa21d1c17c8fef05fa0a3c46a81230ddd011e045817906da011cb2281f100e2097ca1a927b012e472401c91810b2e0a4c1d7823883e3022c02381f10f5e05e4023808b00d20db404b80d90132220ca1a80390a8a154423e82ef251e500c29241f19106081c0f8820e85df0db4a1a861b251d07c60d7808b008e151400a817906da1d1c3af88372dc6130c25e83af00de1aba023c883011607c417793cb03ea07f493b94fd0b16011c2a2845508064c7a023c06d02f20db42a88081008e01240c5816b10dd0bbe0f884fd1106022c0bc855100f601f41b683af1116040c3948403080a08240d981af0d5e4a4cb6282ef103113f62a2855108fa07c4045921d2a9212fa148c54508aa244c90e884883e30a4427e84dd03e113f644195970523220c0bc855108fa15141d784fd2772244c90e8455296a53347a4829089fb11f4107875f115905fe5e684631775022e0bc8551064205fc305872d279a0d1c147817906da0e6419081770aa2475427e847d18fa06c446e808a8c1715440bc817f02ee1524069860b08ce122c25f417f873206043e981030a9205fc6dd811f0c1622041cc854902fe047c08c81cf1b76055c1b6841f291209ec9648a9f048206bc367460b8fa60c841b681b10c161fbc8e483fd0b16011c437460b8362081c44d80470c1621ba3d8d1350162204a3d7d6490341025e04b927b047d1496292827a8a8f0e542cd444d8a8a11343d841bb83c206ec01c83528523151c3d784c683770a440f181ba91df0784265473f89061cfc94945258ef2149496f48ed8c820912475cc6d2dee352246ec1b1280d236604c80032c391f96445848302ee05c43f245b7890616dc46c808091b736ec46a85811eae062a46cc06b27f52356091876491a70d1c11082fb0e660302467c0af119d234617e82fb03ee445a467c0a90162220245ad1910db212f23b2cdbb0316046e071816302361d92456c54508aa114c97e841d1159186e1e0861b0cb21f0434948ad8bd2498a39fc73f09351abe24581cf0db10f561b683d48ceb5614122463d8c7a22b20dec157024a151433a86af0b3e2a7cb1183d3037a1b3a3ccc6c90f3222b62c8859f0ecd22a63be8735153d19be6bf8f990cde4302098c13120712276b139520913706c410448998b164eda367c36d07324ed408c82930d9d224e10781f18a8a120c9fd81f12525223e0bb818a91070ec40bc484380125bba0acc159108522060c583af069521be83e824290bb06bc8db9180909b062c0bb9636811708fc957808a8d8f) (ReplayFast.packedGroup 6 0x230c8b08b2f163a5954ad08279164910ce00c843302fe524c63e4433803210cc00a85350a1e15644619161179a131c5b082792b422e92219c50f086515e6b638ba28a8f0e74929452595fe028458e44fd989209e461644bf897e0c2452f96812add12fe617863b18a910ce376914e84f7000c0dd425d8626015a11ac35b046a10cca6d882302761a3211ad15506b610cc0a094da844304241c582ee8033006401341cd861e00020e0c463117904861b386350eea191c050882310523c1426288530469009e0908b6b044214440908027038209740c0819f03990976ad0967284430884090833b04ea2eda110c121004e539c5dd82210242009c12e84d1033e060403c8c5e84bb1bb4b1f4221804e539c0908bbb0722009c09087dd0aa2120c03c84d7174e1344b1f96b30e12062c42696371ffe1b1c12e41c1820607020e6d5a12cc90706ad08d6c8243009c28782210242117423181cd044e07045e58b71056213dc4878917162a4574450827b068b060459741c1839a048422e82210a1e009c1a28b7309ee515ca738b0522c22dd40e08181163d0d160e6822702421174110850f004e0d14a738bcf098e13dc487891716324574450827b08bf06045994345839a048422f822107220d1403c8bae868b14cca2b890f12361bb43d4427b8a6a0e3c0ba81730aae02fc08284be839b0484231845f002a2d5403c8b5c82cb143c13d412182ca00541108027020604820b2c1cd0442009c1a280150206059227ac1812ca90d1600a850f0a6609842ac88c322c20ac65e5945716b9073600a8221004e0734a73812182422dca0e6c02702060734158424389a235920e6c24300f20732121c50f04850ac60138221068a156c46191610fba040c00a850f098e58fc3848181002a040c2ad88c322c2131c29984cb05620c7438096048997156c461882509950d161108015004e040c2ad88c322c223048ae87dd2da6131cb2a9221068a13ae5a888bd1729132e32388bd162d0ac658182b1169d131e5e7945716c113066389457186912fe26493ae8943134461e4345872a0c5cae483371fcd0bd66f58bdc85bf18ac3178c3684bf5a346154221ab42009a103cb150c8e2d72062c0c5160905e658c80a116c105965b080a784ea2f32013d66904420b7c1a28027112e081c05381652cca144412f416585ea05940bc84d1033e317a0bcc4a31bae5acc6c188c31196175c8b087fd02f24dc4b128a5f0b661b3430c871b11fe12842bc82b304e6291a0bccd1704e605e4677416585ea35b46b08c6d06ba134429a80b506160592053c20705be0d1444b82f52cd20884013845d09ba12fc29980a7124a1ff405d84831ba6067c62344bf9ada31b41ae853505a223246a44207acd2081c239c009011705542938473085e01c408f841f0115081e44b802708ba01e426e820702ee11ca24bc35906ba33ba24ac133035912261bc87b08137073c04d447389ae1bca07ac37901e90cbe271832e855f135415744578716115a226c37711190c0618f83008867144c381434588460d12217c1552c3910861b087e6856f0adc37b4055a66601521dbc38d076d100e00a800c87fb08746bd4061873a01821eac3690d2d0f4e1ad87f485ab0e1416a423d847a13021dbc10d0b5d0ebe270867080af0dcc02b4345868a009c22f82df002a489c5b44345804e0b7c03c84630689081e22a82070bd2188a1a7c383070e0e14621434987060e1c5ba4345802a2dc41398b5c867700545ab43158a220d7405a42f986ba0d6c60b42f587060e1c68c40b386ba02ca0e0c535123e20c44618def28da553c6bb85570e12199408280bf03810b7e5cd802705be117c5cc42df804e01e416f42ef81de4ba2176c3690dc6230a16fcba108c62e6a148c62b2c49097e0cf8d6c83cf0dcc412802d22aa0c0c18480eb06523154380944481b700540f3400581b600120f3c1e71735009e01393ac83e32f5c7278c44804f088400a825f16e6009c090cb4d16d607c45ba40278242009a12fc8c905220b7c288801504be0884176887910fa458445096250ab214cc5b0863517750bb613980d485bf097c00a8221052709cc5af4291802a097c013935d1e19009e0138d7284bf097c5b3427b8c76515c31a84eb0865097e110965f112e2e94121c3910dda32b2110c55103da064a104c0a116a507c6299863a83d70d649cd41e994be2e4a0f3cba30c762d4a0eec4d7092a5b9a0e1c611041106f6042819282cb4ecc69b4107976e2eec3348b6a81ab041c5af40c58c8e2d32013c551032607b42a8802700f2225c3f1407989ba01e2013c5510322035406280270d6a15440c881930a8a116cad3841f083a12fc08f808a820f297c5a840278aa2064401380d592061c72067c74b0ec6130a013c0c50aa206440c9854508a6115490e841f083a19ec25f811f004d03162a88191002a11f43f1872511e2033c48180d309861d8c3af80c4819f22b416f87630ebe047c062d2c104124e0c107408b824a009a00ac55102f2005404580c506da0e5c1d9821d2b5e1ec444e818a818b031400c8014818b05e404580c506da5722062c179002a022c2a8810701ae062c06a80cf0a8a222c1b683970766087418e95af0db205940de80c51b1e4bdc2c58595098e19648e382a8837b00542a8818b0d1e1a240134165872e08741b691a5153e))) (q (ReplayFast.packedGroup 6 0x1c4438583870e86251c1ae81d30f1618a431885ac808f011c0688ba4823b06bc18f8e9881a30064023800d099a143c0cf80d1037609bc08e81c0869b3b24189861f239e46da08ec3770ef200646ad800d0a1e15445a98b251742055c23182750aa62d9c460891b122a2e242a38dd90446064c08e85a3024907060dd80d10032011c00684cd1ab60702137c1bb01a20064023800d1ab60d343bc850f033e13345a98b2517422de423182750b2637942a98b6717122c2c46083a30a5a0df44558b3d0a9a035c6ec81052ca21c243909191096211fc90c959f078e1d24a5f826e869b13340e0cb53174207045d140fb85120c4407d85991bd106ee0dc80d10032011c0068d5b0a1e13342ab88c322c202142bc411796a6191c58540d18a1e0064023800d033e13346ad81b9022e143c5928ba108c6154c460891b122a034208bc019001a143c0cf84cd164a06ec5bc83cf16ce0e446c187090e2a2e241898289073e5004a05811d022e166423383be8377143c0cf8b2501a7164c068c0cd1711013e10e839f06f205548c68241153e02940dd835304ce034402740cd9be6149c1a6817701a603342338211283506e60239668824b1bec3c44047808e049400c800d099a14c4287855711864584ad084c6824b143c00c8125001a13340dc8bcd09ea14c419885ca837312ec0c081b889eb2e1c0c084f48c1b03ac53f41258a1e006458c800d0d7a230c8b08125179a22942e5d5a1179d13d62668b33037201f40e68b74824b2c6435e88c3104a393c5c382eb2749011e09295a1008d137646088c31236458448a8b5128ae2e5224bc715113d0d165c9840116c9011e00c800d0a1e14cc2668557118645840cf804709ea118c006850f099a067c24b8344808f143c2998019001a13342ab88c322c2067c27a8019001a143c29984cd0aae230448d8915033e094c00c800d099a143c0cf84970a6606042878b31165e011c19881cd1641125e006850f0a66155c460891b122a12ec129c18116450496ad0812508aa1334299850f0aae230c8b08253092e2c0ca2b8b16892f2094387864716bd094e22a850f0a6613342ab88c1123624540928252892b48cc38094e284a7143c2ab88c3104a13ac26586231606200c5af41b381ae094c6ec4125ab42125c22a81b308c62f2c0928b148367115429984cd0a1e154c460891b122a230c24b836d092a06cc2878b9304c22d9224ac455092e14cc266850f0aa6230c1b684dd039a125458a8b1706622c1a26ec533099a143c2a988c309ba379418b85cb179618061308b728b974584452829b1705137658a82611609125eaed849708aa1334299850f0aae2304461891b122a12ec5ca870f1611125e22a93a5073212ec29984cd0a1e154c460891b122a13342998b091bca0b8c5bb44959bca464c5c24455803200321a8c4cd2b690bb66819221187d097618986fb0dfe555414f859928010776a2b8c2e833f0e4c6d3412585da1af203ec38f1b4d009e1d5835104b90066013948108aa07b403e8455033e125400a801903ba16340aa85272766107c3dc812500e2022c06384850b3e000c2e541dd8c02125c26e860d0a6607741848cd9097309e45c941dd8a220eb443b887910fa45748b088a103ba09fc2ac84b918d11886232855a8c370c2c645460d8c0231b46a4853505a1107e185841e8c030e1c1c28c6c89bb351c63581f91ad912e629a82d5244204145c98465034234fa25bc38505a1067e0cf807d1735125630d8551033e064222ac19f2cd108d61ad85130a6a0e1411a8557016a1254b3644339c9e349a016c8c3119620943fe9155005a0c240a08d4719b238540e9441f8612348a19dd16104fd067e081807d1776009c0cf801900fa107c2998433067510963e988ba8677109419d44338a92117463e80d709ba1154b1184090d121802212cc7f2b422ee220fc01900fa2eda0cfc19f020601f45dd419f80fa067c594441d916209fa0eecc312442336208fcb0f1c9e2df208ccd232962301206acbd91c9e311a03ec433004e154406a807d0f7a10ca03ec5491bb2415c34880d708aa522408c811f096e12e423e841d083e00bc369807d2d7a521a03ec07d0c1a103a0bfc8a516b9036e6948bff114a34aa06ac433004e005406d80d508ba118c00c817f16ba035cb13853306b211545c986650849035606d80d503ba188413c8bcc8c4300545b041dd81aa036c28785330ab2232c3fe862103ba0d6413c86cb06970c245c941dd81b6143c21980270a66156446587fd0d665a9c33283a9002a15445a780d703262cd418f834a81ab036c219802703ba0352257c35906ae2d3a06ac0152c4e03545b08bcf172e18d4b2c40d5a852143c29985591186232c8b087fd01aa1b2ca2b83091729036e00a8433004e006406d845d08c605fc5d0853301ae589c0c084551726081c332838d29d9036e06d81ed2dda036a0b2d5a10325036e21981650302036a0b2c019002a013431784af0a6605e40b28bce895f18ec5e584af162d18be5818b5f0c5e2d8206dcba50a66036a317c53310750d2e1d1826d294e0d1c07d834a8c472c0c7278b4e8c4310cc30dd627004d182e1ae90c48c0b04942cf45af8636558a2cbd3450181165661a863518e110ce21985510b23040c0c84433803210cc2c88463165d164621980191666005428785330ab2) (q (ReplayFast.packedGroup 6 0xe4012850f003200340c78531099a155c461882522c2188ca2b864702962c5a01cc0250a1e006401c8055031a06e40068b890a621334b7b8557164a230c8b081f117421c5c5d1862b0f0e1b7407f8a09167907c628784cd17125bdc7c68b24837300e402a9669031b009400c81b90302143c00684cd0a62155c460915d031a59d4000831b295106e601294cf00320094a73850f001a13342988557118645841b985510f8e1a7c5a48b47114a2c0202ac039004a143c00c8055031e003429884cd0aae2304461886322c22e245bc96f7164a06e41c4917b16cd06e608685f70e121c5c6a08ba30f8657545d0418f801a2c2c23d8b7881b71eecb1c40558072009406d8455037201540c084cd0a1e55f40c7850f0a6213342ab88c322c207ac59095d5166107ae26685310a1e369cb7b8325218a2e520dcc02522f64e9206dc039004a006406d800d0a1e060426685310aae23048ae9675031b01f4ad18b1a81b70064012800d01b6052e9d2854f0345036e28784cd0a62155c4619161104a539c06d94b12b462c0206dcb85170622945834039804a1dec2a880390512036c0e691750b6205540c640db807220f406d966881e74584412938881b700e41b98025061e1154a7580db01e61b740c088710a1e13342988557118645840688b2f25862cc2079c3a10ef60dcc144815506a6087c973830f281603cc2dc804300e647b206dc0250072115406d87c10e0a09f206dc02506e60c3ca75850f099a14c42ab88c305120344a7b967f15fd0346298850f1b4e01f41928b73218a2dc201cc0250072034406d84550a622de49d68dc717420cc402a8ba281b70de402740d18a1e0064140800d0a6213342ab88c3104a036a01cc025003200e4068800d0a62052c0dc95a927d21f0c5bc820d174506e6006830306f2067428781eb0e4e06e495b87c30cf219cc25a40d1804a143c22a8531099a155c461882522c20a040f895a901a24fa20f8c531099a155c461882503e207ac03e94b117e90a06012825da9ee4e9201cc50f003200e40a5800d16ce01f40668b24841b0cc45d041eb988a01f467c41b98a1e14c42668557118645840dc807d1a1e0cc468641b998b6575462e414ba39a009201cc0250a1e006401c800d0a6213342ab88c3104a53dc06dcb0b1c9e2de2068c7c301b652c460595d5181900e6287800d0a6213342ab88c51042230c412803915fe393c590403980fa00e41a8404f8f8e5722023c34f017500960dc8025008e143c00c804f01a2003429884cd0aae232c3fe8b6103d62e5a07dc4cd0169034628780fb01a200345cb8531099a0c240868557016a2304462832706ba218c41082d7179e052c0a481c70a5a01dc0758b4b041a22ea07dc0d10502143c0068531099a02d41ab8b86809f06e401280470a1e0064027825d06ea0aa40068531099a155c46088c322ba4584b668b33098e1de4764822301f62d2a154c04f16c209cc5ba425d8032011c01281b9009e143c0068531099a155c46088cb22ba1ff4b66825d16ea2ccc5b08b4b04f2075caa08bcc84bb0e0c13980bb19a9013e41e800d0a1e14c4266855711824574b6688c322c2055412e839d043a2ccc5c38357009e2f3c154828f16961b6c22483fc809f57543c6804f17990976006850f0a6213342ab88cb0ffa2e1c1a480ba81a30e045cb40c585120e7c0ab82a9043e0dcc973825c804b0344023850f004a115426689f71bae1c54062883d09ba2d449ad84b8818b143c2668dd7118620944fb8715033e525c0628b510c8e2c22062c50f099a375c461882513ee1c241cf834504e6191c062806116010d1628784cd1bae230c41289f70e120ea4581831322aa47b40758701166a0b0403081f71de247a43b4421b8df60d34b5a41c18fda157207ac7cf298900960688047070e143c00c802501ea0034266819f13ee375cb5987151182199448d9351068a086c5914123a776126a07ac0250ef20344023850f003200340cf9351038205548ba83bf01ea048a1dfc50f077e118c3268844877f193461341c18a1e00342668dd711862094326812501d61ab458040258a66011c28780190382009400684cd13ee1c545ca860b172509be1ae90c503d1009602381c101a2143c00c800d1b1605540128bcb0756118c3004025899a375c461916113ee1c240cf83870a660092122c50d1d0d07060688047070e14cc2878019001a13344fb8dd70e2a230c8b081c1172a0d74b31878d016a1b74312830315d2526211bd16106ba598c3c680b50dba18941818ae92d922f7a0e0c00d0a1e13340cf81c10512143c6eb88c322c227dc38483870a6600945988b4901ea0c4c37f92a10efa15aa012c28906e60d74b31878d016a1b743128303004a392c15e8a9f046e3b2458d41c18a1e375c46183870a660a24412837303822c5c5a4831322aa06bca1741c1a2c20d74b31878d016a1b7431283031c965b24580402586e60d74b31878d016a1b743128303288a0094122875706823fbc0399400809f189402740d1808e0e1c1d4850f0032154406881c1001a13344fb96b30e2a19945bb826f0abe2e0c231826116c6577c59c426f870e5acc33289f70e1214cc5a784af04e602d45b18303107e2ce20e0c3870a66143c1858357016a06ee266800c81a3011c2878019001a13346eb88cb0ffa1acc461916113ee) (ReplayFast.packedGroup 6 0xe7c079c37705123b24189954d0e0e187c15e8239239d02d6ad0808589260214012802d0032003426681b91182230c48d9161122a03cc08b80b51726351c07a8d3a816b00940dc88cb0ffa230c8b088c11236133405a84010446355468b89f70d661c2465880611a69088e01281b9099a230c8b088cb0ffa02d413f80f5019a338205ac5331aa635ac1c3835d13ee02d4b3186b30e120c0c36e82231a65045e0798181010903ce00c8025005a021400681b91182246c48a88c322c220942668237022e03cc69d80f51a89045e60b8d6b1aaa393c8aa82791a6a03ac6778117196103ce8b0882502ae09bc200827f01ea30241258d0b19c20a248ba8373000603ca137cd53182a0be434382812cc634cc67682658dba02aa11bc019004a00b400681b91182246c48a88c322c2209411b8c051a8e351460788b7183a100404e8cd90c4a46946804237804a00b400c8085001a2ee401281b911864584460891b02ae2edc200827f04de0dac1228bef07562fe208fc825023d0216249808508a903d61c396250d365aca042c19f004a2ca2016c0f5010a00b2118c915021a125a07ac493005a021407a81e7804a2eea07ac0f5005a009400c81e70462003426681b913ee230c38587110e2a458411b883d1a8d08de4fb8709070e5acc14a8533004a0d74b319625016a1b742d986190606088c53b85ac84470dd41d48155073e0a2474380ab288a555415e8599056e088cb42423183ce009400c8231099a067c4fb8715107a313a118c3870a66359c633835d05a220f46a141e7870e1a54012801903ce115426681b913ee5acc46188cb0e161c4438a91610ffa1acc69a8a611a460d74b319625075a16cc30c861b0a5e56444708cfb04e618da0f3c00d033e06e462388cb031b1ff435940f5804a03d46ab802d03021f74016836f003200946b484cd18da23ac03e83172ac6346207ac02d004a0064006819f165206045cd402d804a00b4029c513161d00b613e8025003200b40298c13183213340dc838713ee232c38a87fd180a02ec3e78c0126a20632029c019004a09f4016835b00a613340dc88c3119620943fe91551c9e4e6c07580f51a6e3524383886b062232ca07ac4ab13ee1c2407a83030c361be43e785d880a735a41c383c301ea34c2016c2f9005a304c60c821f182e14c426681b9070e27dc0e988c3016a1c543129161061630143c58be318021b74ac88c7717f209cc5f7402d85f208d402981b91186232c41291610ffa5a5c727939b005a35b46368d371a925894143823119e100b617c81b911961ff49cd88c3104a393c8b084cd0a620e1c4fb96b30e161c4413281e70522351c11b802c852345841c396b304ca0a1c1488cef196209ccac88d1685230e1cb5981d305021e2c30c8a2d0b750a1e38080aa83cf08d463581e7050230c2132ca611a6a074c3c586190b75014e55e8d691ace14cc1c3868700a6350c1848a5f101a54fc03188770b66186448d96b10e1a1c4c2d640538d0e34c4380823518ce02ac675858512365ac438482810992134413280528503375c0e988c3104a385213ec02504fa144cb3995a1181109f69d2802504fa0bac5cd41c18eee0e44b1f88730e161c440e0427d88aa06e4461826f904a009408f425f856e088c017424b88663022122c3130535087e60c819f17b10836077950e83bb04340858c4a831f14d4110418d86ee1bec69683130512191431c8aeb053e1762055c37302ae0e7c1898289288a555415e92e70dfe0adc14f824480cb043442740398e023a72012c50f0032063c00c80250072063405580650a1e15440ee87170b1a003429884cd03722304461886311564584106824b1bb2415c348812d1dda041438487470e920ac42598463224611f41eb857f09d60c2415a420d804a00e4055801900ca07c61d48ef083bb00640128039031a02ac032850f03ba14c40dc88c1118645748b096cd041a54543dd81f1025a4b2cb25420d8a1e13042318291097e3bb410f41dd83ba1e043dd812d041907760ee8a5f04be15f4776826f0a6a314212fc27304ee33ca0f8c0bb09f907766b7827919e901967c687c30a1e4ae40328efd25960dfc0c7850f03e206e46d388c322c2087c52f81dc83e307c452f8cdb04e6340a10fcc3704e6097a106c4ed017607c4a8a8ccd04e633f20f8ccf504e63472055c50f003202ac0c7c87d114206e400640ab8032009401c818d031e3e3438b917b001a14c40558b731f1a003438b853103d602ae066826e814b02ac0528599057507ae13b8bca837314c4375416b87fe05aa0c7c5fd007106366c58038822f1c0450440d1870602ea02ac10d081500e601c802500320154068800d099a045ca8a850f001a14c40c741178a1e14c426685571186209408b417f851203fc78491fb06221132068c0550072009406894cf0302009422a84cd0a62539c287855711864584412820708c6132c581817f16bd0346012805500721154a6780d0829704340858b2281a3143c26685310aae230c8b09655004a0daca73850f099a14c42ab88c322c223048ae8da7064a013415880d10f1a07ac1878b4907360a1cab140558072009400c80550296063400687170a1e14c4266818f8aae230c8b08578831b00e402a93ad029706040128019001a21c42878531099a155c46191612caa539cac780d080ab))))) (q (q (q (ReplayFast.packedGroup 6 0xa4400640a3962a2c5c13f8b02811f00b400882810536040404780a70e0e4034ad08ce4811f144c14d81bb001a3724461882522c20a1c5e685310a9a108c0a68157179e1dd41b48c0f29861e3404e803b0c4e10ec004888908fe4f0404784151016028a143cbcf04fe2f32080c1010722144c1438707201a003426696b30cd256846714287872214cc3bb8513029a00340dd96b32c7e155c335866d0cd21c2c38a88c322c20a1c1b481d30f16215c2dd428799ee0a1c6a641018722144c15494c502025acc33487d3174104062a681570ef2222424384c9020211acb5f42a98722144c00681bb2d6603743348bca8537055c148c1bf0012070623581a1855e068206ec3910eee08541b28513029a3724b59963f03a6230446188cb0cd61c5431984c5104a215c0e080dd02bd0a060ab827d8a9a11bc228822f8cf6105c2c3822f1f8509be268862081f31c0424380f9057e41e2132c4e3059508d67558024823b2fc448a8bec81f71c0408e40118022009407d823516c623d413c8b4c846b09dc00840fb802208d4288827716c609e45a6840301f606e45b288c3110e02aa11ac01104ee2dca059c7012a39004600883a9046a02cc5e58b83018a3bc2059c025075215440599595069200945b98b85179e1d3400684cd107a5a8cb5982730cca2d243258b5e846b00440ab823517962e0c3bc8b93004a14a49808bcd00a609760df800c846b08d45ca802504ba3e345e7425d8612055c2998053001a100c2a494292a7e199423784170ffe478a12cc8f51de108de29486a0846b00941d485510165048e2378236816752740c94011802202cc5b8851117061d3400681b91186458478682652cc502ce008835d0a2256540598b7506922d8c49f874d001a06e426688c303a6360cb5991610e221c2c30c85bb2cc502ce0089595004a14441c180b3170e09cc5a784030c9e1334b598b390cca1844a9a40b387065654012851107521d3400681b9099a230c8b082732cc61b7405592c116c21844059401180222e4c00883a901f6100c7784011846a00440918b64816711bc05941238a2209640dc88c322c209cc091966316762d4431287d684b3100c1398b50849717c467f42359f1a08d207dc53107020d74288830901f508d611a838106ba14441848a5f1cee203443b887d0c4a16cc48d88a116ea14cc6d7953f2d62156426886650bae1864366845d0d861ba430788f3148614ba11ac01107021444012830914be108c73b880d10ee21f448d88a1046a144452f887d114206e40068879004a092c58c852307a9092e2888a5f10fa22840dc8239a766003211bc549082e119c22942358b66144429987ab2d62156436686e911ee239413982b280232ddc11a830916c614441ae956f10ee246c43e88a10372003400c842308060e0473b880d0b6609cc66a8a1d0a661eac00896b0846b3e345c14229904a55d2111c0130cbd0866afa93c48293247c418825880cb1c24032408581de05240528085103d066e0859314832f05341ac80ef0a2e0284b6c882710c21fec182828504520a92076c3690eea0a1407686df05421b8442882d70432065a0ccc1990336131210fc7c328bd048610a812084370e740eb8319053e578a106c3690cb900fe0d7918110ba17cc01f41e786b25b5a0d6d6b910021e5a0c7c7c5290905fe396811faa9e04660828426822f181c0604107860e02961068e4e804b00b405280252a2a041a042c4e922d500960128bb9004a021400c800d01ea2e3428881b911961ff452f8b9a820f59a407ac02d014a03ce1cd80b58f8e06aa052c02d0aa2016c052871710e20642052c019001a13342988085004a029405a8d231a6a349c288835d022d02d60068b8d17361bd443e88a1020d029602d8181003200342668085005a009409480d5016a1f1c8288b8d060e40e43a888c680b7021401680250032016c05280f5001a03cc38487bb1a8103d6052802d00b6153c07a40a5804a00640069673023d016e02d80a481e7133429880f31a463004693851306b6045e20f88b281e711ec6028c09021a1bd4a5b88b880b7154402d40d5821a042c62740b59a46311c6e88d34814b021401280192ce6029426681b91186209406a96f7023102966b38d431826319c0c78d30810b021441e8085005a045c38b80f3022e021401680250032003408388c3119645843fe80b5014a2ee4091c5112c490296aca81230c4a01342a7815506f21e3c8c6828f0149048e0918d3304ee33ea091c0bb07062daa05ad595020e230c8b08d55019a02d208bc0f32759041e24981b881eb068c01640f3a39a00b205acd5304fe3382042d66904ba00b60f3802d004a00640068b8d00a71334299838d0e2a08c42748d82805b00b405a80850ef2014c296837d08aa03cc07a80c5043503d60168085016a0094029845501e60e7c07a8b7d099a14b429986b306ae0c2c43d887d2a7e208445081070cca366c37c845d18fa206c06b84e3024503d60128b9a81e700945cd817f004a2df40e88b2880a703d405a80850ef200b4012811702ae0e7c079802500a6047e0dc811f1185045e08b812501d606b42898bd90c2630220d6c21f033e06e40d68c58822f045c2898bd9181207446004117843e067c62c88a3188d03d605a80850ef200b401280191aa219446098387046a0f0c6338d3102ae) (q (ReplayFast.packedGroup 6 0x45a15bc10d020d0ace1858383062908be237822e846314dc11840918a9a024213ec54d04f9086e2c7821a80b30a5402c428b89aa1cfa13fc37b0d31024635d809084fb055c448426d8f8e13ea12fcb8517061ecc5bd4043965e010c598425981d64ba2095c5350256155a00bc017087506de14295031d8906865d18131172905e60bc8bba82d7412c89284a7220504c648a882b0de9039e8b080e7172a22dc5c940e7980e09fc5c9408f8ace127c1364001811e15440c880e7052a0164012808f0aa200041d88001034204c40c5400f8aa2003a073c0e702d506b626681a984b20032073c0e7052a215402c40e78aa2023c0c881ad01ce06a40db800d099a097c5e585112dee20f45c9425f81ce06dc00684cd035a0a5402c825f0a22067c0dc96f71186458413f883d2b1e337212fc0e7036e003426681ad035220f475181d50ab623048ae87f7172907562328bae836f4ecc07341ad811e2cbc07381a9011e06b428893b3001a06e4461916104fe2c720d6c08f166106a601281a902d7023c9d640e7a74a023e012829500b2039c1de808e81cf009413e80e6825755a44614125ad7206b440085a50fe503e63b187e881cf009409281570522003414a80591bb2035caa287010746154407c8375030203fc41e8ea324c21f8c073800910da0b0c0db85c305fe075415940f9882e055c148854d1bb2035c29187010746064c1b5831d076603e40b5812b01ce116cb4f82bd233610fa07cc28b01f105ae1b583a302ae0a24a278be7057a555412f4125852a01642a895a11bb215348ef819310fe0f34092816a856b3ef47c484ad1f510ace6488053195504c610e8488824704c409142afa87217ba154d047095a43ea13ec29526160162125c419091d08ce87684ad2075039e1a380e683430dac2d740dd8b1e162c39e405d9bfe3e2202cc24b099a016400d801101ba01741ca82a914fd0176266810b071e01f42748dab0e12368c41a89230a26144401281a9118e017415b8c0700a6306a06ec02500b2004400d824b063a0dac251855101ba0a240d087dd2b5a0ad40c5852b24c213bca9b823305ce20120d0d1cd051200940d4831d099a0dac2518a7f107a08cc0d08709037209f4b1f82f51185037601280590022006c12581a9063a13341b584a30aa204a407982b3055e1f7415a82b705762f5461780dd18ad0aee28881b91142230c3ba838900a6043461c8bdd1cd208541b38deb05060cca15bc7dd063a540215ac2e30682585c0c542af856614440dc88c322c213341b582af012e09fc61c8eab06522f72159cc5500a631d2157cc5300a631ca154c0eb071e14c4251807d021613a43308dab06061c24a0096cb23d9092e006801104964e92143c291003109f6638809718e9092e12c80188473027421d41a18a22144c5ed4075ab422dca021c51104fe11948a5401b96c6004402c8075008603d400d8287001a14446d3837f05c501d62a88074822b050409d92e8808703d400d82d306d631042888043188614cc0d093b3187e014c41e8c3a80870dac1cd95c3183d006e07a81a905522c7c021823909a2133418e80f50352010c00d836b001a2dd413e824b022a0914582427d89a21fdc41887010a460f54a958bf684730c7400d85110a6a155cb7b82391a1209f40cf84028473230c460831d06d60e5414482451fce2ff200dc5351a3e34845fd83930036144c6d388c11a3a156423294931a25010e07a82870086133411c40438a225bdc29a85110aae23048ae8b750726360caa78709020a010c5b2401ba2ba1fdc6838395003506865e98523055e06e42ab8559187e128422e81a0855f14cc46088c322ba09141ea82ed00a630ea154c5510552062a13ec5110a6a5bdc2ab827d1986341490a88c285530aa428880f5163e040c00684cd03725bdc4619161239a341413f8eab19850aa607a828783522dca13ecbd317f637445f9425982aa0a420b4c169142501669d6801180b200445b1413d86da56b2008c011027a016412c802d03520dac5ba8b7116e6144413e8b4d002a06040068b050372014c461824516c909f60d48b730a2209fc1b389170ff622840c08b0502be06e407580b38166003212cc2f70021059e258847f111104f602c801105d62d8a008c05900222d9a047c5511d6901060ef804080b3023c008813d00b208d4b518b79160e00940b38b85080617340dc405b882e0caa02cc13d0a9e023c0088235169e5a8c5bc8b0700b6040c02c800d170a1af4461882522c2160a11ac18116f104f6047801116f208d409e8181080613345c396a3012e2e0a09ec011011e2de4ad0808f00222de411a8181027a138c12c8275169d0966016846b180613cc69c413d811e08d45bd84d11022156c460891b170e10045c14131826204f409b900a846b055c13e802c82473e2c7cc81331f01023e04782f7024506ee18e87c70765048e0478551032608d47c68ef082031e8c823408f811e00440918101004a06a629484248247009408082d304b104060808025037659a493081a9024600340298287099a00941c885112d66199493081571d4600242a6889129e106a608081bb2cd208e41c884cd17462e8428881a8850f20f469e41bb82022e92091c7f9024504060c081bb001a1334080839905c65a8c140c39103522c520ddc29b004904060c08b18814f) (ReplayFast.packedGroup 6 0x1f4001800100862d3c201805300a1010e0018001170609e4021407d8006000402dc015170d014e066801080a3014c5bb40438022000c0008234802300442888003000200540168155170e2c840cf80a680231544b15800300022de4ad08b848007003c00a802d00a24c2c00a802d02aa0a4400880030616003c0068531099a010c1c386b30b260c5443d887d1042228402d8b95073a2cc45e580030616075202dc015005a003c32980518bfa000a021c01500862f340018015029e2f3a021c011008e00540168653001d00463098003801e00540168043002201f402d800300a2164c129407d80a2093c021405b80fa000c288800f00860054016819f0023003434180108087005401681ad00a2000c00a802d001e01f41b181d30c4a0a5c0c085110c4a1e042998015005a0554148805b001a067c58e8043164d01f6028818100a256845988051000600540168155001e0a440068593172a51e45a4405180a2003c00a807d0059014602884cd024d014602883630006074c2a88ba10c5a2d4c20180d30321014600a802d00a2003c03ed30b275901460288015005a2e8c11b800c80a3000c2c98b89002a00b4007805117460df435d8565243218fc14f807d167901460018015005a2c945d18ba1016e0df4232832f1731000e001808f06de01442888015005a0604599815300422ec43d08b968007000c04780510a2200540168155172e029c00a84cd2dee117a001c051002a00b40aa8bcd014e144400a802d001e06e400188c306762d82047c0151749014600a85cb1749000e1ce837902aa08742cd9135016208fc2e3800300a20564047407d86320bc420d947c80b308741ce859b054608741ce859b2332078c13d82cf0481006ea128b8880231514228400f801e01f400a802d003600440ab8059160901f60078015005a060403e8533003600440ab8b6706920c2c359887d11420a1c00684cd1b360c5422e809116e501f600d801516e9006e00a802d001e055c053800f002a00b404b81812d4601f4237801b072213341dd96b2812f59a400a802d001e055c0538015005a01f4a4e8ecf012e14441498ba2812f003c2a6807d002a00b40ab801100365274266822f26323b3c295846f082e06e446587fd0d662d4c5d1815306be074c004862504fa02b421e407d802a00b400d800f0022055c03e8181014e5a8c23d84cd050101f600a802d00360e44007801102ae01f4289847b29620f0c411891b08020a446ac407d80fa2c2c13b8b1480fb0054016800f02ae029c778800f0022006c00a802d012e1444066807d0341025e26681b9012e232c0c68ba080fb00542a882508037003c008801b002a01f4016401b801e060400d8015005a3b3cb3e401b80360054016800f0022055c1488ba5179a00340a7c14f01b309e45b0401b80360054016800f002201f60ab8b1900b311ec053401b80360604007401b801e004402c96a30035016600a802d001e055c5e78ba5014e003c00880d110fa228400a802d1b361174048401b802a2c641da8ba4801f003c58f801b2749011e00a8b328037055400a802d014e003c00a8b3300b22c84b69801b00a61334591804716620acc1278b24808f0054016949d0035003e9d2800f008e055400a807d014e00b203ec01516e60abc5ba404782aa011c000800f00360b0c06c942500fa07442888ba3049e2e5206cc015057e2f3a023c2870019003e012800f0037006c02380011641011e00a96d300362cbc58f8b331cbe247c8b080d91652011c598851106c6098422e846504ca2c9a023c01b002a5b4c5978b1f1666397c49287fd008e5684592401b8002006a093c1a9004901d60e08c10803700940938b7100ea003400a8b7500360a44a49815516d22c14232855480eb006c0cd851103a201d45b3419b802a067c5ba4127804a14d41c7812703362e0c72f866912464c5441a88a102ea02fc085800d006609bc5bd419b804a15440cd888b014d066e093827503360abe288819e8337066c5e5427583360744ad08ba0833719a40cd4127802a2f340938bcf057e100c13a8b6081eb59845924015802a03d20eac025099a366c0ea881b055d053e288853106ae009418584cd037244d40588315118603ac196885f22c20a943c681a52bdd00560a78f8d002a0094aa281671de10abe27183b882cf55142a781550b0e105c29383a70162033421f88f10caa190c39a82e904760aba0a7c015275903d6b348015ab1e005442d8024802b0054008854f02ae03d43bd87c7020606049f488a7001a0aec3848531099a11ec5848389021a17dc0b38868802b016400a801b02060b0c006401580b203d42a8814f002a0034ad18b490a220d8c0dc88c322c21e34312818b016214ac6f987c70736152c04a8417114e065439195fa829f539c081800d029e144416582d1163a09d458f42d18a2201f40dc841d16990b2e597807d16e101563848054829f1f1c0a740ed871203b2161cb21170a0afe288807c841f4c2c0c541538c1e11e40a941b7ad3e4c8a0b3c8af02cd053e081800d16622dcc1c7810b1b4620cc2a592cb10ce229c5ca87090bed045e0a781b6817b1a04aca88f104ae181c2a7921f017a19cc6a085e906420f04a7e820f011a045c19a82be85772d9415d8b04857f1dbc3b885c905d10aee28984cd056d045e36286c90ce6))) (q (ReplayFast.packedGroup 6 0x28245a340df80562cbc0c180ca80c3037c5d080cb00c22f340e581e880c3037c5d0835d070e0eb41a580df17420d741c383ad060600ac59780cb01762e0c5a381830e9a2c54006853700c21c243d4891f123606a2030c289073e47b403081df1de2010437f807081bf00ac0d98b2e805700ac0c7800d01be07445d040df831e003429c802b019606845e686a30e12037c0e58b928343063c00681a1179600ac1c981ad0da22c520d6c1870195063e065818f174207940d68b9302120e2c0c78ba103422f2c01580cb0a3203bc42792e90e1214ec3518bcc835b063c5d080cb0fbe063c5d080cb03422f2c01584db0e5a0c5c0c3876b0b9e2c520c7c0cb0a7a00ac1c2818f172602ec43b848309a638040e58bcc831f00ac0d08bcb0616042414283630eea032c0fc939b179a21dc0c7825b16e10686ad0816d0cce032a015cb83035a2e4c0dc80cb00562f343e284db234e27bc3928b47063e06c40d0402b819623a45e581b500562e820dcc0cb11d22f2c0da8ba106ba003429c81ad096e2e4a0dac1b9036a2f341c9853b0196070c0ea81e5830e2c520eac0cb11d22f2c97480eb0e02074e270849c838704240858b930bfe00320dcc10502da06d45e683930a76032c4748bcb037204a40c38a7f04b22c520dcc1b5179a0e4c29d80cb11d22f2c0c38b1525d203ac3809162835b06e45e680cb11d22f2c0d6883d162906e60e580ca836b032c3e6839b06d62d1c18d83b28367061406541b18ed6170411d41ad81960244006942517260c4c227883122ba06a6975858516b901061888289073e055c1b980ab25ce1bfc378829f008216d20d0c31f0edd00160a6862b0009067e272847710e9045608a84e120a1016602c80a911d22d7a02cc0591606067c0c180a8833f2c74006942507523bc459a822b16a101665ae83a900b2067c58e8ef104562cd20cfc35d0baa067c617810b2d9a4c54418869b2dfd067e1ae819e80b30d7402c800d16a2067e48a829d124901665ae80590752003429b944b0e123bc40308b3480b30c4c144891f104a458412294c320ce0ce413b80eb0dba0b045a68b35036a584402c8d7a811f1364238808e80031f4c000419b89c209b20ccc51d275104fe82490b90266408202ec13f00ba050c0a08f78827f3e0c819813f2009063616f8c310c5a31aa0bac59518d105660ac8173ab42000a0acc15929ce05640c080af01ce02b4293830702120d8c142838b0126553c93788311066003442f886705ae071c0b980eb29ea1b7415381a5012e0c840e14173850a0424183954f1062217ca7f82a500ee0694225809682b3060405780e7015a054c04985f90b261c243dc800c82a71f1c000414f81ce02b42c98092825f032c001862b016d00ee31585fa800b0da445285fb145e243c01d915d033205cc0028174825722646e5412780161fac43c400180020d0a08ec0011a95046600081e4820f00044b840e780022e42069c00116dd032e0008bc4818300045cf40b780022ed2057c001165902b60008b80815300045ad40a380022c4a04bc0011689024e0008bc881230e4c29d87eb123e20c46f781730e120462047c53b0ba101660658598806300c4aef805900fa0ff41bc808e806300c41ce8379043a05542cd95df03ae0c643e4856680630ff4018808f86da035c0c440598d06577a018c3fd0126087404796990c4a19240188058811f577c1fe81d7043a024c3a095dd24d6570409781b1259e16fc105407d843a57e48c640758b7e4b3a038c77d0efe0302029c7c500a6016a007c51f001d016e1d2888480a7195ca3b405180e21812023c5270515010e0008b9f16b609cc5b7402d80022eaa012c379039e038c11f401583d62dca008c53f0a15003e3e885f480072f1c000c001001e0054001802d2616004200cca9f00f9000e00180510a66010c0128781003200545c1802d008e2d3c316825f047228ba028c01900b5011e20184cd0159009600c80911709000e0018b070033014400c8091008e00940298533099a100c00685132962209441688c31232156460e845d0c4a14241434053899a134400681c1175d014600c802500061334268800d03822c32023c019012200940238051002a1334268800d05ba2ec2028c015048613340e0800c808f00940018015099a134403a800c803300642998053003214cc04880970a220d8c2ab88c322c21e2c36e8047001a009424184d72a51011e04880510032025c28883630a66155c46188c11236074c00780430006005448a802d033e2f54023811d2616039a023c157094618940078397043a0db454f81b306a5006604880510152144c047847b001a006424184d70a46083446185570a6a0a6c023408f8a26003c00a8d4f020e5bdc0828dd918e90146047851300a202440478513001e028c23d800d0032120c26b852329760834b688046815b003c201836d05563722028c53300a1028e1b08513002a11ec077800d0256589c63a408f808602b41b180910152074c04785110a66155c46191610006003c00a85510146083c016408f8c4a000c0078551011e0092056c091012d02a600180151631023e54f808e812f000c58b4091ab42010a047c18b00fb055c1ce821d06da46941a980af01520a3c22488ef005d014e28980519afa155a021c0032cd100469d28003802a00b400780112616) (q (ReplayFast.packedGroup 6 0x70c062c387017621dc48d830b0a7607446f7816d05a900fe5bd803f005600b41d480c5025e064c3a68b0d00c22ebc0168127171503165bd802d001a14dc0c58b27018a01845d7800912b600645c58041167d062e3cf8057005900fe59f818b03562c3401f802d233a238c593403f839a073c4118877121e09e491d8baf16aa0c0c60794c320ce0274150803e839f177401641cd805a09e445f8b54835706ac0c541c383062c9a0d5c02d08da1b948b7418b80c2062a0c9c1830059062e34a8387175e2e9c1ae8ea7123246748c587fd00620eb41848b8a807f00fc5bd406180c200b200cc309070e0d74342806307a6065c00c953e82fb00b4290800d01fe134c241849882db041438484270019030e1c3817d01850186a2181692315015e0b68bb1072600346d1810b106a248c0c9830306122e2c0c58057262a37bc332870900c22cfc3ed86110bd615b43b741938726368c8ae887711ae062e5d788e916f505f6181945704e6079c4878b8b2af62da20bdc4f109f105ce2928b2882d31e0434a81b90f9e147c2d44159885a10ac80b412f89b617b208ccfeb205e40d408c903082430f141b88b6880af2c9c006800906ba1a546ea81d10606462c8ce805716f503160c18b0c8167102404340a382b20002041c289072a05a2000c19301660004041818b0146048405680c5012600ac07380df077a034c334831d2a62247cad092eb00050486041818b0166000407380a3052a073caba882310c601e400683b701260316ad180968167020c0c581930732216404b40198d9a186438985ba8003064c041818b014653dc18b84bb012600ac0de8001000602cc48f8e5f01a6073405680ef0bf6189400c812e816720949759575015900060c580830976031400040838166020c00196310325020e0598083005602a40c580a302e6034c09094f7012606f490b8e5e82e702cc0c580d702e6199413581d7012d05ce0c580a9010600ac05980d70146064ca7b8093037a22dc487891b0f4a1c240a9d651012d02ce041818b016605cc03c8153029e00320b9c083024202a205ac37f07020e3406080b50125048601580bd84f20302059c0e7010600ac054818b0166024c1d38279016a0302059c083005602a40c580a30166000c0c983990fa606aa059c62d116e13dc2fd890f016e03ac48d89150165020e0c980a9017a024c0c58157014605341cc87dd02e61c240be8317038602b404b95910c22570c04180d30ed21dbc19b833d00060e44090948b05f602dc0ef817b049612d20e1c3170fba0e6442a836b23da5004ae1849482fb05cc0c580bd0126039c38a80de82e71f740c580bd012606f4051817d01a6215405681d502e6039c1c68285060e025c190822903850756ac8809682fb1f740c58399015202f4049877701460d940a682150722025c1908611010606ac00180ad02421464aba80b7104620b414c891901ce11bc0be40bd8316064c3e180bd012d073e00080028387247c43282d8837b14dc06f41b9800605cc0de802a836b4684210410f854a043c0a240df80f2003206ac0df01aa350a0d9c071080d004628e8417002106c603c819080a301e40ad851b02ae01420d6c51b25bd06968288773204d05960b29041216204dc7d4416582ca40bc09c8f9282cb04ec0a18f84823b04740b2813b0282402a0b2c67f204d04768609015026a40e2045c3792c1901e60d28193011601e4239408b834a064c0608165000606b4056815709060a4404584d7297602dc097877b023a145417941a582ca060405181ad015a03bc3e580e7050a0c1c14d810301260e3405b80030a3205341b18775298617ecab384f7104618940d280a9098a0db494d416583da05920d7c277005506b60ab8291036206b40ab8181012e028c1b5831b035e53cc0d9809d2bba1d040da8625145e000c3bc827f0f26390496f41b5835e090466886e7039d06ce01f868b000506c605b81ad0302028c0548647105a24641cc94570006020c04b40c386b2030c1d641ada766064a002c369031e14ec3bb8004835304a4630805c834740c43048f94812b1f1404a41a1901e42ca0cfc4a5094e414a065c0cb1b6216841e4418f8a760d5206fc0d50212319a065cdb101960fc41ec8faa81973e841f290ce814b14e425b408589b6147c24188de8057032c0308bcb2886037c5e680cb00562cbc0308bcb014a06145d08387010a063c00685370fa21be48fb959f066e067c0d087ad0e121dac18c8b468343032c0158b2f030a2e845ae8665034209cc5b841a1819601845e580850fa2567c19c802b165e0e7ca2d8b46833f032c0158b2f00c22f2c0c187d116ba247c412820704e62edc5a38b7126da18fc10d83190591065e1c3931c831f00ac59780a505c902160158b2f00c22f2c3bc8157031e09745c980cb00562cbc0308bcb030a2e84184818f01be2f342a1810d0e2a23a40c1819f17062c545d684cf0109063e5c98b5d019600ac597818517422edc0c18b1500c22f2c06587d101be2f341c6877700c22f2ca6281971705037e06580611796147c0158b2f0a86068c3df82ad08623bc2052c4e10195021604284e7014901860158b2f01960684030887901be08a45c140df80c221e48b087810196063c1588bb701be1b5c58a41a183062c520c7c06110f2458441280df162a530c83380eb0dba) (ReplayFast.packedGroup 6 0x2df459488790dba189404e83a7104a530c075813b009a3a3c5a0413b88d20002087c1cb000103263e280008097060c587403d82122e340e8800d000203240628bba803b42d400e8faf02860004887856d021e441200ed0b50276443c00e901f02664114035922d2646012c7eb906f21ae16f4403884123ba00042b691050852067200ed0b50276443c043804925e24d3400e806d21ae3fec98490911fae00040a0856d222a44141018429007a41ba0a0c141000204341704141a16a443c016813b828204ec80f8581208902865dc8b1701422d7a009c06b0025023604680308343526459e416783060002056c0ad02cd004e28d80810026134c2db418d9f963f8c09d8fce830306840c0818d01ce43420d0d0e92276032c884419f89c21dc20cdc02d033500a6014922c833b01141e5402d833a03e401690d6833b3ebc0618fa48337111c21c8199819a443a0cbc46d0331064e25e8747006d06467dd80df2211016e3df805a821f043c06080df1f49043e7d7810f21ad063e29e96bd0bbd06360c090f083170c4c38096068303045c0619110802f15dc00b40b7882e11b4a1984d90f4e389c6db408d86320ff405b81d705e2571404686030e6905f671f827082f70e7410e94dc82eb14f426d96de82d705ac15484a9094a40fa0b7c163008505b600681031f7d059e6478307190d05667df8fc101ce3eba0a9c7c500b50546081800c80af178402b414f82f6177a0a2c255028a42c425690be828b129c0d0413782060ad209ac5890001049e0c38000824b061400040b3816600da090c51b0931047e11990cc805b0fd4016411787e600b2087c3f1005904361f7802c820f0fec0164103899e00b207fc3eb005903e61f4802c81cf0f9c01640df87ca00b2069c3e3005903461f0802c819b0f7c01640cb87ba00b2061c3db005903061ec802c817f0fe401640938716045a03cc09300f1020e1878082817b0e1497440758d5601d205bc59d043502d64748000815f01c42d340ad86160c2464240a9a04605647e440a78052197a011c1410045028e1f6802c807f00fc0d1409789a600da049c19f209e12b489e4079a086441c2549112807300e4ab540678446146c87a405d831a05d202ac51b0001010e02a804300b9015e0338a1a80ab017432d813502723dea01fc03f02865a22010c5e70041013e230802c808704cc09d81371efd00fe7d8813b1f0d00de208879b0059008620680cb0059000e092802c80030004010883d006e000c006403780f2164401f400381ce008405a803f006e000c00080430e12013c060835d0612375405783ad1a823c7443c87c322c200ac6fb80b71d5602a4139869101a5013e463803e8087000401f802106ea010c1cd81ba80870004010870101fe039c08680b5007e00dc00180c103220d7418483ad10ee218c16d82832a1a03e424e403f812600fc000802101ce060405793b3284a003201fc093006e000c060835d007e039c25b80af008621dc48d891501bd010e01b80030182297c07340378f0206e401b80bd0152008400080fb012d00fe29d803e806f00046748021804206440218001006e01e400680cd029d00de000804306f2008406080ad033a153c001804f01a6034443b887910c6458401b9135016e575401594830f86087c0068d4100aa039a01bc021018202b4000804306f20e9c2a7804f01a6034443d882110f2458442f8877033a000c3bd8057016e57540159483043e095c006858f006d015e0b38000806f03ac431802101820e0c3ba800106f2089c056830b06ae055408380e7248a0a143c2810d06a60a9437082d7028a084c08781c9006e0a640a88838809f45ec021c021018202b41858357009e024c02b800d0a6e065c3848dd5015e053c02180a302ee054a051c021018202b4185835700ae00346ea80af1bb2010a02bc0210361013e0108191009e00ac05480210179013e6e380438042010a01fc1bd015d0086000836f014656840018021005602b40278093030202bc1b1803f01a651e404b403f80020554334818f262a02dc08580a6805b00fc5cc802d030a568402b80c316f5015e05f8057161a55d40168e4f0a2e12046af40c3805a1f7c02b8b0d017e030c07594c3298a2eba061c0c30059039618e819a8187146c3ef8701063a29fc27094f50ee20b040d48203010d02fe016882322ba02fc06180e4817f0484411915d001a040c05f8b8b278a2ec205fc02d0fbe0f443968103005a02fc411915d023e34ba05fc82322ba00b405f8121001a030e762844f0185048601680e5830a2c9a061cb8b03962ec205fc02d0fbe03945c5802d0186015c5868361105a246441388610206048421086dd049a02fc0c28c6318be3a9c63240bf805a209c4308057161a108436e824d28ba0d8418382851046218c8ae87fb029a04241c593c504b60b5c199816f1a2a071c10980bf072e099a090c44500590396016872d01c9030e2c4802c80c35774af44057805a00fc0c38b98807f015c8ce802d09c200b401f85731759015e0168057007f00fc5d84057905e048201fc061007e00b45aa8127164e030c5d385db00ae2c32093c03f16aa01840168193161a13dc5d388e304e62da202bc02d164e1e7c0938b7b00ae128c0be406180c22eba097c3110401049e1ab80c5005900fe030802d175e0d7401f8687161a)))) (q (q (ReplayFast.packedGroup 6 0x1d8494540478ade000201ac56f0245007e037800100fe001c09383790306011c18180ad0db6185c03c934d010209ac00f806b0d1e212c03e80352626027a01ac03500ea19f204fc00106f2185c003823d0302029492d8571013d01e60938007008e02b430a87190001011e00080070306148405986db00f202dca1f806b01c202040238676816f1bcc03c40a5844a165a03cc0010306001c094800d043a031c05986db00fe0de405b81ff040a185c47d867d01620334967944901ba1d9c03c80010ae20292066c26b04d2127c19f92af22c9031e1d2959c816f000405986db000e01fc05b934d08e202f630a8408816f000400681830252051429f83790a4205547b4826b10960374344868f0d064b3c057867d0886080c0a5811881670004003812706f2060c2908323010e4e8ca89847100d24ebc00681450296031c08c40a582d61aa4015409f809604fc3528b931706040418380e7215d02762698000813315b4000407fa922000202dc4c302ca00340818137019a047a003c00129220de40039135006208741ce805b2b0e01d4134405b8002148400391350062022c02d817b00fd01ee59e8b1b03a22ce2025c04b004d01be270800080b70004003913500b615b4001c40f0005016e000803109c202ca003c0fd00020274003806f02aa08741ce83790b36148427080f70132027c052805b048e01ec3ca8dca814b000409381832625027e000809d000e01bc2708099024e060c3b787710e5612442cf80b3262600040aa821d073a0de42cd852100b6091c2b08643267902663ec94370ee101ee00084e1073a1cac17e876b0ede12442f1817502f901be0008155043a0e741bc859b0062465c058918d0c861cd4270829f2c99001e00080b700de00c41fe80b1000e02642b8922280df02dc04f958300021d4c0aa821d073a0de42cd81270306056c942806f04e2178c052807500f5027e00084e1013d02de04e8155043a0e741bc859b05fa1d243958747014a00c404f8000814b000405887350ae2110204fc571016502760008319024e0de40c1931300c5024629f933c80f74c4c1234067800214840aa84350ad1018e10e94192319016e8cc82a30c924632027cfc5226e037c88c401788d6104c271807b002d00ce01980d702ee02dc0cb404b809e00aa01ed5a1026a00ac0138517000200f4031804b0726016c0338b8501de5b94b798823001a45740bf40678fbe0f42025c0012b42061402580eb01de29fc5904063807a0c5c00081cb2b4204d401587df004e145c5e783690c56018c006960703161b743c18b8680c7009c09a802b2b42000401e81cb179e18ac0c28b33062e13843ef851702ba14e408580630aea2dd41c78d7525d218345c34063817216340bc8fe30d4e040a01ec0012b42061409a802b007a009c28b8b23172a016c5cb889701ca00345bb8d752b1e2d9202dc393000900f6000858900021384ad0802b024a00f43ef802700b60dac18e8701033e1dac2f2815b0002146c163873d051a1b5415c82bc80b7016c59080ef0095016e00084e10a360b1c28b815d0716042402d8005170e5bcc0da884f001a1b7438494f500ce109a02dcbcf04322e12025c03b166100f6013851701e600f444b800d00021f7c0c284e116420adc0da81030dba15ec58d403d912e00341c580f3004e145cb798da3106220943238b4f2b462ce2013c05b1776012c59480270a72225c0064027807a2df400080271736016c5dd81a717721a8c3e68127161e012c594831d0396225c1628b8d01aa40e41c5811480b700f45be80b51772016c5c68027173600040258b29024e2c3ca1280910019016e01e8b7d004e2e6c0938b0f009604445944027807a2df401380b51771009e0258b2900c614ec02d8b0f12c2009c00c8b8c804f018c02d8b0f00962ca401e8b7d06260274975802702922daa04ec05b161e012c5948063007a2df41898b572cce55ec2c2406380022eec0e58bbb171a016c587809d005600f45be804b1652000405a88971772003413c853902262d5c13b8457017a2dac18180eb257a014a02dc04b1652000402d8bbb039602945c6405b807a2df405a8bb900962ca41ae81f9107a2e3201ec063177256840318bb902d200ac0258b2917360d5c04f805b177614ec13b82d5007a2daa02dc04b16522e6c0318bb9013e00040e58897171a003409d963d16d61c2402d406380962ca400080631776072c44b8b8d001a14e41108b0f0282061c5cd406386c6012c594800100c603145cd406380962ca40008063001a061c0488b0e80c7012c594853b0726000408582ef030e2c3a025c04b171a018c0878bba80c700040c28063173605a43e89639005609e45ab409f97360c2c04f4063800206145cd804b171a060c5878bb90d0e2df45a0812f16ae09e401595912ccd012e0008183161e06145cd896100c62eec0258bb914be006443c85370fd60032025c04b013f02d45be404b800206145cd80631776012c5dc80010b260214006404b80c62eec00086870095018e1d38001028206745ab809f1772002c43c87eb00c600320cecf8d04f200aa0a0c001161e05040c18b2882832c3c052c14117720d7444b80a5001905060008737074a2dac09dc00104e62d5c3ea81ae813b539c7c685d280c7043c5c68381061214643c0868508ae002c406806329c2) (q (ReplayFast.packedGroup 6 0x5640b8761008a01bc0368015018d011640b876100de05b43ad8070807b0e4c047401d80f200f400e8099019900f600e809900ce021c1028045007a0692022c067010e080c024934d26ea00740338099007a443c04b907b213e3ffc466830d044e08b405f809b1fc9007603380a3010e022410181fd040a030c9788069008a00740544045a5e201a488290e508b242747fe88cd044e08b40468fe0803b007486b908b1ff2178416692a30216015a00ec0c120de424400e8ffb0b7a0114166842300be4e4c42340c380ce021c044820501461bf40548133203e030480d40a9a16a0304856406780de031c03380a3015204e40ac40a99f7e44fc07f910e80cf019c7df80350029019e0a8806700fa1d3c95a40a38146413402d903d0152414406190448153028c04c904c814701e422e80a8813710dcaa9408d82c606da044c09b0065015e02b92028033251c29b878104ee2d8c0b38b0704f200645a78b77011a2ce203bc06f011101362d5891e800b009c5a48b01163600145a5403d82061bcc006402d824a04a200ac077002a00bc016401580ee028c03b8015003e00b6037802c802b00dc0158027009e18ac01e8ba3009a0c0406980910029034e01b802b004e013c31580d3009900f601b81270079034e5e78b85004e00dc5d18387102a2c5c00180148147009c01b802b169204ac315804e813b027405140d184122c2a066c0cd221e037486b40cd81ae0354877409f80de027a065c167160d026e0658047013502a60549044807b00ac01e80270c562c5a065c047019a030408691148137026c065912e819b026c86b80d321e5032e0659104809f034407080cd01be03e4027912081a3038406690ff020e0644027c047009d03360708fad1f6a0344066819081c3038404c8021223203e48a140e180423f12066c0471f89031e06380cd1f5e03447db40cd820e03e488240c7a24e3efc06f910e817f446487b80c3228500b601690ef03323efa054d03d0182413200fc021015216fc35b801f005e454c32c40a98042011c0194023804602a2051c06700aa16da019c033014602fc06340a3819a034405190ce819b033486d40dd822e445206bc0cb018644fa06ac0e721e5033606190fc818f00cc0738117219500ce01990d9219a034c8734033806643ec065911e806703040869106800300cc000401380260002062c14f000102de0e980008167048400040b1818a0002057c1ad000100460088000815b13fc00040a5a8860002047c08f000102160428000812b0254000409f90ea000204dc75d0001025e21c800081230dc4000408b91c60002044c895000102063ac800080f3141400040758cee0002039c5dd000101c60ad800080db36dc00040678a7a0002031c4df0001014e29f8000806f11d4000403588da0002017c7d1000100963ef8000804315c4000401f8ac6000200dc5210001003e28e8000800f006c5d24003800214840aa8183043a0de409380070006007c0079513004a5bd40718021073a166c0f1828f03660d4c281936f01d2417c01a802f153d00d600084e50011008600081ef064604a40b7856d004100be2df85c50ed9009600786b10421003e0008025024e000c00381e1064601b4039818309c200dc00740258002001c0368073024e000c0f0832306f2060cb7a8035006d007e0008003000e049c1bc81830a42007cb7a808b011200940f080730646136c01b40258002038c08d848b03de063c2f3856d012d007e0008007003e01cc1d7401f81ee038c007c00306f203f403140038006185c00040038002001c0ed81d70a42055400f8003001e009439e80dd0b3a14fc057402580020de429081550ef61504af6878e801f00040c1800703ae000c094801f03b6003c0ec812706f2009405880e3005e08940299313091900de9898042805f000430e837101ba1962012c0010a0e140400381db001e0de410e88fb231a171c0fb81f50c3a19640378067006d000e000801f000e076c0078379043a136c38f8025000610bc017918d0b8e1cd4976402f8002001c00f84db03b6003c0128003085e1c7c1bc80b1014a000428084db0a7a14840aa933c8007076c54f88a903f6000a012c0010a7a076436d83790a4205540fa88fb0cfa0094058848b2679007e000801f09b614f400381d90db61ac4017848b0979016e2388000803f0004270800100ea060c00381d70252054c0ed801f00f201c430a805a80e300042b88248803f000403a801f02a6001c0ed800f03ae0de4290815503fa07d43b6824911f619f42e280b10cb201c430e85630a1501e6000818303ae04a48d1805a80eb000400f800703b6003c1bc852102aa07cc47d867d016201bc048401f800e075c0ec86db06f208740aa85010a06564c1a98263090e026a003c00100f214f4037801f0906001c2b88192800f000403c853d00de4d94241800700ea14840aa8745090a52d4135407da8120fdc0a188e6800f000403c807500de007c003818300fa1d54379407d800214f4021866f29f215c4245819280f300040c180070252049c006807500de007c1bc8155008601e403e8081284a113c1c9915d10ee2e2405d8b76810301f45c381d1174901f65918b33164a04c459040798002054ca31878e80eb0004037801f000e049c19180750ae2000c0008615033501d60008521006e) (ReplayFast.packedGroup 5 0x2c8cb66800c801704d40158001004e0014315800b003217ec0758701016d002e01a80cb026a00ac0008027000a37dc48c87fd04f2002c13b8b4f16ee2ce40188b62806b04d40158001004e00146fb89170ff655d400cc1670021001600c8b95021e2f3c0028b17107a2e1402483570161001609a8019172a043c5e783870002009c015815d102a09e45c28b5f0e020a2418980ab1c96001200cc001004e0e0418480190f6a2c5c28b87b7102a002c0508b8510f21c04412815f01d628245a4401982ce2cc408482c700322f3c184853b284a0b54006835727662e1200cc8970192059c02b401784f22c0a008c135005600040138b171bee24643fe87b504f24e6c13b8b0116062c240188b04801f2c1c0018b628003003c000803500ed000600b8001075207140048011082e02bc0a840118022005e037806d005e00d400b8167017a2c0402e8b48802f070400680010752062400b8ea300f5004600083a90012004409a8053001a01bc036802f082e00041d4800f00560714331847f00be0e1c118804d02ce022c02c8277160a2dcc59b8b650d0a04bc00c4059826a07c4000404d826a00041d48035005606243728279026a000402c804c80bf04d400083a9006a00ac02f81890dca036202fc135000200ac045827716e901360008387163a2d3c039872e800301bc000806c80731b743848038800300940178ba3009a2c94000805f001a2e9408593150cca0202026c0250116059c585813500be00340128001174a00ac5b3804d27c9017e0128001174a017c14d803d1649017e012800900210006087802500022e9403780c900d901760318160802307140df4001804a0714000800904ba0094000800917121e7c0038b2502ae004423f8103046100060298025171200d402e8b2502ce0004585800d122a247c2d5809f174501763cf803d000e0032024c167166100de0a68036808701bc033403980de1daa01bc0f101d900b60168393070a2e92016cb25070e2cca014c0d1004d0096012802900f20052014c025003a01bc0928029024e00b4241807101661c0494f402991920094037806d00a600940148039006e02b2014c125005201bc012812701721d042ba813d01064c94030804280730494014802500ba04f4024806f004a049c01c807c80bb0494014806f004a049cad0800d0b1a01a40c6805f00b901a60b9805f001901260378025023900a6034806f004a0124014866e80d3009409383d1014d00e602980ad010e556c202803880cf00543b8405f8216028a02bc129001a052c0514049804a01e2022c06f019e0312019c0911de100560378015006601bc00a80210199))) (q (q (ReplayFast.packedGroup 4 0x160403593230045004609a80010012008402381710096011404e803e801f22940178ba2801304d40008027004a00140078ba30a2a00ac315805500de002c03a801d002a04140048b0b02ce2c94aa78831106a45844918787007237ba004c13500a601bc02a8075002a0094004801d0002009c0158005001e2e8c315815d007628bc0c480eb01de00a43378b7900260104043400f80aa01bc0128005000201fc04280a5001a00a405c8fe500ea040a005c00500de00945d2810f112e03245c4800d00160044007801b02ce04a40ee8075002a040c8198307034203ec5bc401181b6002a007c053004a00140488b6717462c2c44b800d0192043c056800f16f21c0400883a71a82032402d8095032a010a008c0250311003e09a800517120e241b487750002009c28b802b001e2c940ee80f50a72024c97488311066085c8b08867006e5412007c0651a81002e09a80250065001609a802b0752001401780a5001609e4778812d16c1002e09a8001000a01fc00580a5004e00ac1c38815002d002e09a8005014a02d40158279169d00161d4800b0ba60044002800b026a00ac00080271bee24643fe890f22ba0d741d4939b04ee0064018810f005a02ec13c800f169d00c609a802b0002009c6fb89190ffa0d749cd8b23028e2dda00cc83d2766) (ReplayFast.packedGroup 2 0x94002800302ce2c2c004802b22c2003a001c135004a07140008011001a0024005879f000a009c0158b25005a06240038da3021600bc418869d22c22d9c2bc83ab00050046241802500160014008803d00a22c92008c1350002009c0158025000a00240178ba30c56004401080470096007c00a804f2176)) (q (ReplayFast.packedGroup 1 0x440068009004a002c0028001004e00ac0e2800302ce2c2c003891f27ca24545b38b89005e2e8c315803b145e03bc01483ab16f1001e09a8001004e) (ReplayFast.packedGroup 0 0x26a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41536 : (runProg 6 (evenMask 217) (s41536,get4 s41536 0) p41536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h64 h72 h76 h80 h98 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7165,(R u1 Z3 1)⟩,⟨Z1030,(R Z4280 u20 20),Z1030,Z1030⟩,⟨Z1861,Z5118,Z1861,Z1861⟩,⟨(R u124 Z2662 124),(R Z6134 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3620,Z7580,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z4506,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R Z2107 u42 42),(R Z5328 u20 20),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2822,Z6380,Z2822,Z2822⟩⟩,⟨⟨(R u106 Z505 106),Z3854,(R Z7773 u99 99),(R u106 Z505 106)⟩,⟨Z1412,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z5523,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z6578 u99 99),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4042 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z5964,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,(R Z6763 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3434,Z7266,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z4320,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R Z5196 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6192,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,Z3677,Z7625,Z267⟩,⟨Z1323,Z4546,Z1323,Z1323⟩,⟨(R u106 (R Z2188 u98 98) 106),(R Z5373 u20 20),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u24 Z2850 24),Z6424,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z557,Z3883,Z7798,Z557⟩,⟨(R u124 Z1457 124),(R (R Z4771 u8 8) u72 72),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2359 109),Z5586,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3029 124),Z6610,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4146,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6004,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3228,(R Z6842 u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R Z7363 u99 99),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z4380,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u98 98),Z5233,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2769,Z6242,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R Z7717 u64 64),(R Z321 u8 8)⟩,⟨Z1357,Z4600,Z1357,Z1357⟩,⟨Z2238,(R Z5417 u20 20),Z2238,Z2238⟩,⟨(R Z2888 u88 88),Z6508,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z3994 u8 8) u72 72),Z7825,(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z4790 u8 8) u20 20) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z5666,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3080 124),(R Z6650 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z932,Z4188,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4892 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6038,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3294,(R Z6873 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R Z7524 u98 98),(R u1 Z101 1)⟩,⟨Z1187,Z4433,Z1187,Z1187⟩,⟨Z2042,Z5271,Z2042,Z2042⟩,⟨Z2785,Z6280,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R Z7745 u98 98),(R u65 Z434 65)⟩,⟨Z1388,Z4690,Z1388,Z1388⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5455,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z2964,(R Z6546 u98 98),Z2964,Z2964⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4013 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z4812 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2470 80),Z5760,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u124 Z3096 124),Z6684,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z979,Z4232,Z979,Z979⟩,⟨Z1823,(R Z5078 u20 20),Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z6084,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3310,(R Z7015 u64 64),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,Z7181,(R u1 Z10 1)⟩,⟨(R Z1037 u88 88),(R Z4296 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1865 u98 98) u99 99),Z5139,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u124 Z2668 124),Z6144,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3637,(R Z7590 u98 98),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z4511,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z5342 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),Z6390,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z518 12),Z3861,(R Z7777 u99 99),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R (R Z4756 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z5531,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R Z6586 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4047 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z5976,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3180 u64 64),Z6772,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z7285,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),Z4328,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1937,(R Z5207 u20 20),Z1937,Z1937⟩,⟨Z2742,(R Z6200 u99 99),Z2742,Z2742⟩⟩,⟨⟨Z283,Z3704,(R Z7690 u98 98),Z283⟩,⟨Z1330,Z4552,Z1330,Z1330⟩,⟨Z2199,(R Z5380 u20 20),Z2199,Z2199⟩,⟨(R u24 Z2859 24),Z6432,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z3978 u8 8) u72 72),Z7803,(R Z561 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z4775 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),Z5604,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3033 124),Z6624,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4152,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1606,(R (R Z4862 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2522,Z6012,Z2522,Z2522⟩,⟨(R Z3234 u64 64),(R Z6849 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z7371,(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),Z4388,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2012 103),Z5243,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,(R Z6256 u98 98),Z2773,Z2773⟩⟩,⟨⟨(R Z326 u39 39),Z3763,(R Z7731 u64 64),(R Z326 u39 39)⟩,⟨Z1362,Z4608,Z1362,Z1362⟩,⟨Z2242,Z5433,Z2242,Z2242⟩,⟨(R Z2892 u88 88),Z6518,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z3998 u8 8) u72 72),Z7835,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z4797 u8 8) u20 20) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5679,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3084 124),Z6658,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z953,Z4199,Z953,Z953⟩,⟨(R Z1736 u42 42),(R (R Z4897 u8 8) u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),Z6058,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3298,Z6909,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R Z7532 u99 99),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z4463,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5281,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2796,(R Z6289 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z455,Z3818,(R Z7749 u98 98),Z455⟩,⟨Z1396,Z4694,Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z5467,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6554 u98 98),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z715,(R (R Z4025 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1510 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2477 80),Z5806,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u124 Z3100 124),Z6694,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z983,Z4252,Z983,Z983⟩,⟨Z1827,(R Z5087 u20 20),Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6094,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3319,(R Z7030 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7240,(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),(R Z4308 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1869 u99 99),Z5156,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u124 Z2672 124),Z6152,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R (R Z7604 u64 64) u99 99),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z4519,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2172 106),(R Z5353 u20 20),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2833 103),(R Z6400 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z529,Z3874,(R Z7782 u99 99),Z529⟩,⟨Z1441,(R (R Z4762 u8 8) u72 72),Z1441,Z1441⟩,⟨(R u45 Z2332 45),Z5545,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3016,(R Z6594 u99 99),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4124,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z5988,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3195,Z6810,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7345,Z35⟩,⟨(R u24 Z1111 24),Z4336,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,Z5213,Z1946,Z1946⟩,⟨Z2751,Z6208,Z2751,Z2751⟩⟩,⟨⟨Z293,Z3722,(R Z7698 u99 99),Z293⟩,⟨Z1347,Z4568,Z1347,Z1347⟩,⟨Z2212,(R Z5388 u20 20),Z2212,Z2212⟩,⟨Z2871,Z6444,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z3983 u8 8) u72 72),Z7808,(R u12 Z567 12)⟩,⟨(R u29 Z1476 29),(R (R Z4782 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z5619,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,Z6632,Z3038,Z3038⟩⟩,⟨⟨Z921,Z4167,Z921,Z921⟩,⟨(R u80 Z1651 80),(R (R Z4867 u8 8) u72 72),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2526 49),Z6020,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3258,Z6856,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R Z7382 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1152 24),Z4418,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5252,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2777,Z6264,Z2777,Z2777⟩⟩,⟨⟨Z343,Z3769,(R (R Z7736 u98 98) u99 99),Z343⟩,⟨Z1370,Z4619,Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z5439,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2921 113),(R Z6532 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4003 u8 8) u72 72),(R Z7848 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z5719,Z2435,Z2435⟩,⟨(R u124 Z3088 124),Z6666,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4211,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5057 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),(R Z6068 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u124 Z3302 124),(R Z6991 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7539,(R u65 Z126 65)⟩,⟨Z1200,Z4470,Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z5308,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2813 u39 39),Z6360,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z476,Z3830,(R Z7754 u98 98),Z476⟩,⟨Z1403,Z4715,Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z5480,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2976 124),(R Z6562 u98 98),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4029 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2481 80),Z5874,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u124 Z3104 124),Z6704,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z988,(R Z4262 u20 20),Z988,Z988⟩,⟨Z1831,Z5101,Z1831,Z1831⟩,⟨Z2628,Z6108,Z2628,Z2628⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R Z7250 u98 98),(R u65 Z22 65)⟩,⟨(R u29 Z1057 29),Z4314,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5164,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6164,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7609,(R u65 Z233 65)⟩,⟨Z1316,Z4532,Z1316,Z1316⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z5361 u20 20),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2843,(R Z6414 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z551,Z3879,(R (R Z7790 u64 64) u99 99),Z551⟩,⟨(R u124 Z1448 124),(R (R Z4767 u8 8) u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2339 45),Z5558,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3021 u60 60),Z6602,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4134,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z5996 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3207,(R Z6838 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R Z7352 u64 64),(R u1 Z39 1)⟩,⟨Z1128,Z4368,Z1128,Z1128⟩,⟨(R Z1971 u98 98),Z5221,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2762,Z6218,Z2762,Z2762⟩⟩,⟨⟨(R Z297 u72 72),Z3738,Z7706,(R Z297 u72 72)⟩,⟨Z1353,Z4584,Z1353,Z1353⟩,⟨Z2231,(R Z5407 u20 20),Z2231,Z2231⟩,⟨Z2878,(R Z6498 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z3990 u8 8) u72 72),(R Z7817 u64 64),(R u12 Z574 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z4786 u8 8) u20 20) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5648,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3044,Z6640,Z3044,Z3044⟩⟩,⟨⟨Z926,Z4183,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4874 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6028 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,Z6863,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7514,(R u1 Z91 1)⟩,⟨(R u24 Z1158 24),Z4427,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5259,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2781,Z6272,Z2781,Z2781⟩⟩,⟨⟨(R Z347 u72 72),Z3794,(R Z7741 u98 98),(R Z347 u72 72)⟩,⟨Z1382,Z4680,Z1382,Z1382⟩,⟨Z2273,Z5445,Z2273,Z2273⟩,⟨(R u113 Z2939 113),(R Z6540 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4008 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z4807 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5739,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3092 124),Z6676,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z968,Z4218,Z968,Z968⟩,⟨Z1819,Z5064,Z1819,Z1819⟩,⟨(R u49 Z2587 49),Z6076,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3306,Z7009,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3615,(R Z7545 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1216 24),Z4479,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2068,(R Z5317 u20 20),Z2068,Z2068⟩,⟨Z2818,(R Z6368 u99 99),Z2818,Z2818⟩⟩,⟨⟨(R u106 Z495 106),Z3847,(R (R Z7765 u64 64) u98 98),(R u106 Z495 106)⟩,⟨Z1408,Z4730,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z5510,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z6570 u99 99),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4033 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1534 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),Z5956,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1023,(R Z4274 u20 20),Z1023,Z1023⟩,⟨Z1835,Z5106,Z1835,Z1835⟩,⟨(R (R Z2652 u20 20) u60 60),Z6126,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3333,(R (R Z7136 u64 64) u98 98),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R Z7169 u64 64),(R u1 Z6 1)⟩,⟨Z1031,(R Z4290 u20 20),Z1031,Z1031⟩,⟨Z1862,Z5123,Z1862,Z1862⟩,⟨(R u124 Z2663 124),(R Z6136 u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3632,(R Z7587 u64 64),(R Z190 u72 72)⟩,⟨Z1254,Z4507,Z1254,Z1254⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5330 u20 20),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2823 103),Z6382,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z506 u76 76),Z3855,(R Z7774 u99 99),(R Z506 u76 76)⟩,⟨Z1413,(R (R Z4753 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z5526,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2989 106),(R Z6580 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4043 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2500 49),Z5966,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3175,Z6768,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,Z7267,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4322,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z5198 u20 20),Z1924,Z1924⟩,⟨Z2731,(R Z6194 u98 98),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u8 8),Z3679,(R Z7629 u64 64),(R Z270 u8 8)⟩,⟨Z1327,Z4547,Z1327,Z1327⟩,⟨Z2189,(R Z5376 u20 20),Z2189,Z2189⟩,⟨Z2852,Z6426,Z2852,Z2852⟩⟩,⟨⟨Z558,Z3885,Z7799,Z558⟩,⟨(R Z1460 u76 76),(R (R Z4772 u8 8) u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5589,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3030 124),Z6612,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4147,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z6006,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3229,(R Z6846 u98 98),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R Z7364 u99 99),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z4381,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2006 103),Z5234,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2770,Z6244,Z2770,Z2770⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3759,Z7725,(R (R Z322 u8 8) u39 39)⟩,⟨Z1358,Z4602,Z1358,Z1358⟩,⟨(R Z2239 u99 99),Z5419,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2889 u88 88),Z6512,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z3995 u8 8) u72 72),(R Z7826 u64 64),(R u12 Z585 12)⟩,⟨(R u93 Z1491 93),(R (R (R Z4793 u8 8) u20 20) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z5674,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3081 124),(R Z6652 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z933,(R Z4190 u20 20),Z933,Z933⟩,⟨(R Z1733 u42 42),(R (R Z4893 u8 8) u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2552 113),Z6046,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3295 124),Z6876,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7525 u98 98),(R u1 Z102 1)⟩,⟨Z1191,Z4435,Z1191,Z1191⟩,⟨Z2044,Z5273,Z2044,Z2044⟩,⟨Z2786,Z6284,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R Z7746 u98 98),(R u65 Z440 65)⟩,⟨Z1389,Z4691,Z1389,Z1389⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5460,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z6548 u98 98),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4014 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1507 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),Z5775,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u124 Z3097 124),(R Z6688 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z980,Z4246,Z980,Z980⟩,⟨Z1824,(R Z5079 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3314,Z7017,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7187 u64 64),(R u1 Z11 1)⟩,⟨(R Z1038 u88 88),(R Z4300 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1866 u98 98) u99 99),Z5144,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u124 Z2669 124),Z6146,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z194,Z3639,(R (R Z7596 u64 64) u98 98),Z194⟩,⟨(R u93 Z1286 93),Z4512,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z5343 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),Z6392,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z519 12),Z3866,(R Z7779 u99 99),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),(R (R Z4757 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),Z5533,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,(R Z6588 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4048 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z5978,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3181 u64 64),(R Z6778 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z7312,(R u65 Z31 65)⟩,⟨(R u24 Z1099 24),Z4332,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1940,Z5208,Z1940,Z1940⟩,⟨Z2748,Z6202,Z2748,Z2748⟩⟩,⟨⟨Z290,Z3716,(R Z7692 u98 98),Z290⟩,⟨Z1335,Z4555,Z1335,Z1335⟩,⟨Z2206,(R Z5381 u20 20),Z2206,Z2206⟩,⟨Z2867,Z6434,Z2867,Z2867⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3979 u8 8) u72 72),Z7805,(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),Z5606,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3034 124),(R Z6626 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4154,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u24 Z1617 24),(R (R Z4863 u8 8) u72 72),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2523 49),Z6014,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3235 u64 64),(R Z6850 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7375,(R u65 Z64 65)⟩,⟨Z1148,Z4408,Z1148,Z1148⟩,⟨(R u103 Z2013 103),Z5247,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2774,(R Z6258 u99 99),Z2774,Z2774⟩⟩,⟨⟨Z340,Z3764,(R (R Z7733 u98 98) u99 99),Z340⟩,⟨Z1364,Z4615,Z1364,Z1364⟩,⟨Z2247,Z5434,Z2247,Z2247⟩,⟨Z2893,Z6520,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z3999 u8 8) u72 72),Z7844,(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z4798 u8 8) u20 20) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5701,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3085 124),Z6660,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z954,Z4200,Z954,Z954⟩,⟨(R Z1737 u42 42),(R (R Z4899 u8 8) u72 72),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2574 u98 98),(R Z6062 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3299,Z6927,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R Z7533 u99 99),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),Z4464,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2057 103),Z5283,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2802,(R Z6292 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z459,Z3823,(R Z7751 u98 98),Z459⟩,⟨Z1400,Z4696,Z1400,Z1400⟩,⟨(R u45 Z2303 45),Z5475,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z6556 u98 98),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z722,(R (R Z4026 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1527 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z5812,Z2478,Z2478⟩,⟨(R u124 Z3101 124),Z6696,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z984,(R Z4254 u20 20),Z984,Z984⟩,⟨Z1828,Z5089,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z6098 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,Z7241,(R u65 Z19 65)⟩,⟨Z1042,(R Z4309 u20 20),Z1042,Z1042⟩,⟨(R Z1870 u98 98),Z5159,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2673,Z6154,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),Z3645,Z7605,(R u65 Z221 65)⟩,⟨Z1304,Z4520,Z1304,Z1304⟩,⟨(R u106 Z2174 106),(R Z5357 u20 20),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2835,Z6408,Z2835,Z2835⟩⟩,⟨⟨Z531,Z3875,(R Z7785 u99 99),Z531⟩,⟨(R u124 Z1443 124),(R (R Z4763 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),Z5549,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3017,(R Z6596 u99 99),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4128 u20 20),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),(R (R Z4845 u8 8) u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R Z5990 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3198,(R Z6830 u99 99),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7346,(R u1 Z36 1)⟩,⟨Z1114,Z4356,Z1114,Z1114⟩,⟨Z1948,Z5216,Z1948,Z1948⟩,⟨Z2752,Z6212,Z2752,Z2752⟩⟩,⟨⟨(R Z294 u72 72),Z3724,(R Z7703 u99 99),(R Z294 u72 72)⟩,⟨Z1348,Z4575,Z1348,Z1348⟩,⟨Z2214,(R Z5389 u20 20),Z2214,Z2214⟩,⟨Z2872,(R Z6448 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z3984 u8 8) u72 72),Z7809,(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R (R Z4783 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z5621,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,Z6634,Z3041,Z3041⟩⟩,⟨⟨Z922,Z4175,Z922,Z922⟩,⟨(R Z1654 u88 88),(R (R Z4870 u8 8) u72 72),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),Z6022,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3259,Z6857,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7386,Z88⟩,⟨(R u24 Z1153 24),Z4420,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5254,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2778,Z6266,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z344 103),Z3771,(R (R Z7738 u98 98) u99 99),(R u103 Z344 103)⟩,⟨Z1376,Z4620,Z1376,Z1376⟩,⟨(R u106 Z2269 106),Z5441,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u113 Z2928 113),(R (R Z6534 u98 98) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4004 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2456 u64 64),Z5721,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3089 124),Z6668,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4212,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5059,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6070,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u124 Z3303 124),(R Z6994 u98 98),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7540,(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),Z4471,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2062 103),Z5309,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,(R Z6362 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R Z484 u42 42),Z3842,(R (R Z7758 u64 64) u98 98),(R Z484 u42 42)⟩,⟨Z1404,Z4716,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z5495,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2978 106),(R Z6564 u98 98),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4030 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2482,(R Z5914 u98 98),Z2482,Z2482⟩,⟨Z3105,(R Z6706 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1017,(R Z4263 u20 20),Z1017,Z1017⟩,⟨Z1832,Z5103,Z1832,Z1832⟩,⟨(R Z2649 u60 60),Z6114,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3327,(R Z7106 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R (R Z7256 u64 64) u98 98),(R u65 Z23 65)⟩,⟨Z1065,Z4316,Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z5192,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z6168 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3671,Z7610,Z244⟩,⟨Z1317,Z4534,Z1317,Z1317⟩,⟨(R u106 Z2185 106),(R Z5362 u20 20),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u24 Z2844 24),(R Z6416 u99 99),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z554,Z3880,(R (R Z7793 u64 64) u99 99),Z554⟩,⟨Z1450,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1450,Z1450⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5573,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3023 u60 60),Z6604,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4136,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z5998,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3208,(R (R Z6839 u98 98) u99 99),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7355 u98 98),(R u1 Z40 1)⟩,⟨Z1139,Z4372,Z1139,Z1139⟩,⟨(R Z1972 u98 98),Z5223,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2763,Z6224,Z2763,Z2763⟩⟩,⟨⟨Z298,Z3739,Z7707,Z298⟩,⟨Z1354,Z4588,Z1354,Z1354⟩,⟨Z2234,(R Z5408 u20 20),Z2234,Z2234⟩,⟨Z2880,(R Z6500 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z3991 u8 8) u72 72),Z7818,(R u12 Z575 12)⟩,⟨(R u93 Z1487 93),(R (R (R Z4787 u8 8) u20 20) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z5654,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3045,Z6644,Z3045,Z3045⟩⟩,⟨⟨Z927,Z4184,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4875 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6030,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u124 Z3291 124),Z6864,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R Z7521 u64 64),(R u1 Z92 1)⟩,⟨Z1160,Z4428,Z1160,Z1160⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5264,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2782,Z6274,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R Z7742 u98 98),(R u1 Z408 1)⟩,⟨Z1383,Z4686,Z1383,Z1383⟩,⟨(R u124 Z2274 124),Z5448,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2942,(R Z6541 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4009 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z4808 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5742,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3093 124),Z6678,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z969,Z4220,Z969,Z969⟩,⟨Z1820,Z5071,Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z6078,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u124 Z3307 124),Z7010,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z177,Z3616,(R Z7551 u64 64),Z177⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4490,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2070,(R Z5318 u20 20),Z2070,Z2070⟩,⟨(R u103 Z2819 103),Z6374,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z502,Z3848,(R Z7769 u99 99),Z502⟩,⟨Z1409,Z4731,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z5512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2985 124),(R Z6572 u99 99),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4034 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z5958,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6753,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1024,(R Z4276 u20 20),Z1024,Z1024⟩,⟨Z1836,Z5113,Z1836,Z1836⟩,⟨(R (R Z2653 u20 20) u60 60),Z6128,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3337,(R (R Z7144 u64 64) u99 99),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,Z7177,(R u1 Z7 1)⟩,⟨Z1035,(R Z4292 u20 20),Z1035,Z1035⟩,⟨Z1863,Z5129,Z1863,Z1863⟩,⟨Z2664,Z6138,Z2664,Z2664⟩⟩,⟨⟨(R Z191 u76 76),Z3633,(R (R Z7588 u98 98) u99 99),(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),Z4508,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5340 u20 20),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2827 103),Z6384,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,Z3856,(R (R Z7775 u64 64) u99 99),Z512⟩,⟨Z1414,(R (R Z4754 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z5528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2990,(R Z6582 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4044 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z5968,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3176,(R Z6770 u99 99),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R Z7271 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z4323,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1928,(R Z5202 u20 20),Z1928,Z1928⟩,⟨Z2734,(R Z6196 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z281,Z3689,(R (R Z7688 u98 98) u99 99),Z281⟩,⟨Z1328,Z4548,Z1328,Z1328⟩,⟨Z2197,(R Z5377 u20 20),Z2197,Z2197⟩,⟨(R u24 Z2853 24),Z6428,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z559 u76 76),Z3886,Z7801,(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z4773 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5597,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u124 Z3031 124),Z6616,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,⟨(R u93 Z1594 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z6008,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3232 u64 64),(R (R Z6847 u64 64) u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R (R Z7369 u64 64) u99 99),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z4384,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2007 103),Z5236,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2771,Z6252,Z2771,Z2771⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3760,(R Z7726 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,Z4604,Z1359,Z1359⟩,⟨(R Z2240 u99 99),Z5422,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2890 u88 88),Z6514,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z3996 u8 8) u72 72),(R Z7829 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z4794 u8 8) u20 20) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5676,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3082 124),Z6654,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z934,(R Z4192 u20 20),Z934,Z934⟩,⟨(R Z1734 u42 42),(R (R Z4894 u8 8) u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2553 113),Z6048,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3296 124),(R Z6877 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R (R Z7530 u64 64) u98 98),(R u1 Z103 1)⟩,⟨Z1193,Z4455,Z1193,Z1193⟩,⟨Z2047,Z5275,Z2047,Z2047⟩,⟨Z2787,Z6286,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R (R Z7747 u64 64) u98 98),(R u65 Z441 65)⟩,⟨Z1394,Z4692,Z1394,Z1394⟩,⟨(R u124 Z2285 124),Z5463,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z2968 u60 60),(R Z6550 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4015 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),Z5788,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u124 Z3098 124),Z6690,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z981,Z4247,Z981,Z981⟩,⟨Z1825,(R Z5082 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6088,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3317,(R Z7021 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,Z7207,(R u1 Z14 1)⟩,⟨Z1039,(R Z4305 u20 20),Z1039,Z1039⟩,⟨(R (R Z1867 u98 98) u99 99),Z5146,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2670,Z6148,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R Z7597 u99 99),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z4515,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R Z5348 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,Z6394,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z3868,(R Z7780 u99 99),(R u12 Z522 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4758 u8 8) u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2329,Z5538,Z2329,Z2329⟩,⟨Z3012,(R Z6590 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4122,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5980,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3182 u64 64),Z6798,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7324,(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),Z4333,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,Z5209,Z1943,Z1943⟩,⟨Z2749,Z6204,Z2749,Z2749⟩⟩,⟨⟨Z291,Z3718,(R (R Z7696 u64 64) u98 98),Z291⟩,⟨Z1341,Z4556,Z1341,Z1341⟩,⟨Z2209,(R Z5385 u20 20),Z2209,Z2209⟩,⟨Z2868,Z6436,Z2868,Z2868⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z3980 u8 8) u72 72),Z7806,(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z5608,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3035 124),(R Z6628 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4155,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4864 u8 8) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6016,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3237,(R Z6851 u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7376 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1149 24),Z4415,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2019 103),Z5248,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R Z6260 u99 99),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z341 103),Z3765,(R (R Z7734 u98 98) u99 99),(R u103 Z341 103)⟩,⟨Z1368,Z4616,Z1368,Z1368⟩,⟨(R u12 Z2249 12),Z5437,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2895 49),Z6524,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4000 u8 8) u72 72),Z7846,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5703,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3086 124),Z6662,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4206,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1786 u39 39),(R (R Z4900 u8 8) u72 72),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,(R Z6064 u98 98),Z2575,Z2575⟩,⟨Z3300,Z6951,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R Z7536 u99 99),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z4467,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2058 103),Z5284,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2805,Z6350,Z2805,Z2805⟩⟩,⟨⟨Z465,Z3824,(R Z7752 u98 98),Z465⟩,⟨Z1401,Z4704,Z1401,Z1401⟩,⟨(R u45 Z2312 45),Z5477,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2973 124),(R Z6558 u98 98),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z724,(R (R Z4027 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1528 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2479 80),Z5816,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u124 Z3102 124),(R Z6698 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z985,(R Z4256 u20 20),Z985,Z985⟩,⟨Z1829,Z5090,Z1829,Z1829⟩,⟨(R u113 Z2616 113),(R Z6100 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3321,(R Z7086 u99 99),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7247 u64 64),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z4310 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),Z5161,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2674 124),Z6156,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7606,(R u65 Z226 65)⟩,⟨Z1307,Z4530,Z1307,Z1307⟩,⟨(R u106 Z2178 106),(R Z5358 u20 20),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2840,(R Z6410 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z538,Z3877,(R (R Z7786 u64 64) u99 99),Z538⟩,⟨Z1444,(R (R Z4764 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u45 Z2337 45),Z5550,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,(R (R Z6598 u64 64) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4131,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R Z5992 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3205,Z6831,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7347,(R u1 Z37 1)⟩,⟨Z1120,Z4363,Z1120,Z1120⟩,⟨Z1953,Z5218,Z1953,Z1953⟩,⟨Z2754,Z6214,Z2754,Z2754⟩⟩,⟨⟨(R Z295 u72 72),Z3733,(R (R Z7704 u64 64) u99 99),(R Z295 u72 72)⟩,⟨Z1349,Z4576,Z1349,Z1349⟩,⟨Z2215,(R Z5404 u20 20),Z2215,Z2215⟩,⟨Z2874,(R Z6494 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z3986 u8 8) u20 20) u72 72),Z7810,(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z4784 u8 8) u20 20) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z5623,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3042,Z6636,Z3042,Z3042⟩⟩,⟨⟨Z923,Z4176,Z923,Z923⟩,⟨Z1659,(R (R Z4871 u8 8) u72 72),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6024,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3260,Z6858,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z7390,(R u1 Z89 1)⟩,⟨(R u24 Z1154 24),Z4422,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5256,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2779,Z6268,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z345 103),Z3773,(R (R Z7739 u98 98) u99 99),(R u103 Z345 103)⟩,⟨Z1380,Z4676,Z1380,Z1380⟩,⟨(R u106 Z2270 106),Z5442,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u113 Z2933 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4006 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z4803 u8 8) u72 72),Z1500,Z1500⟩,⟨(R Z2457 u16 16),Z5723,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3090 124),(R Z6672 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z962,Z4215,Z962,Z962⟩,⟨(R Z1791 u39 39),Z5061,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),Z6072,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3304,(R (R Z7000 u64 64) u98 98),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3613,Z7543,(R Z139 u99 99)⟩,⟨(R u24 Z1205 24),Z4476,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2064 103),Z5312,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),(R Z6364 u98 98),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z491,Z3843,(R Z7761 u98 98),Z491⟩,⟨Z1406,Z4719,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5497,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,(R (R Z6566 u64 64) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4031 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z5930,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6708 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1018,(R Z4266 u20 20),Z1018,Z1018⟩,⟨Z1833,Z5104,Z1833,Z1833⟩,⟨(R (R Z2650 u20 20) u60 60),Z6118,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3328,(R Z7127 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R Z7258 u99 99),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z4317,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5193 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6180,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3672,(R Z7611 u64 64),Z247⟩,⟨Z1321,Z4539,Z1321,Z1321⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5363 u20 20),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2846,Z6418,Z2846,Z2846⟩⟩,⟨⟨Z555,Z3881,(R (R Z7795 u64 64) u99 99),Z555⟩,⟨(R u124 Z1452 124),(R (R Z4769 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2357 109),Z5575,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3026 124),Z6606,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4140,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6000,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,(R Z6840 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z7361 u64 64) u98 98),(R u1 Z41 1)⟩,⟨Z1140,Z4374,Z1140,Z1140⟩,⟨Z1974,Z5225,Z1974,Z1974⟩,⟨Z2764,(R Z6232 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z299 u72 72),Z3741,(R Z7711 u64 64),(R Z299 u72 72)⟩,⟨Z1355,Z4597,Z1355,Z1355⟩,⟨(R Z2236 u99 99),(R Z5413 u20 20),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2883,Z6502,Z2883,Z2883⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z3992 u8 8) u72 72),Z7821,(R u12 Z579 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z4788 u8 8) u20 20) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z5661,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,Z6646,Z3051,Z3051⟩⟩,⟨⟨Z928,Z4186,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4889 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6034,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3292,Z6867,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3560,(R (R Z7522 u98 98) u99 99),(R u1 Z99 1)⟩,⟨Z1167,Z4431,Z1167,Z1167⟩,⟨Z2030,Z5266,Z2030,Z2030⟩,⟨Z2783,Z6276,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R Z7743 u98 98),(R u1 Z414 1)⟩,⟨Z1384,Z4687,Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z5453,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2946,(R Z6542 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z671,(R (R Z4011 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1504 29),(R (R Z4809 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5755,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u124 Z3094 124),Z6680,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z970,Z4230,Z970,Z970⟩,⟨Z1821,Z5072,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6080,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u124 Z3308 124),Z7011,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z183,Z3618,Z7559,Z183⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4498,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R Z2082 u72 72),(R Z5321 u20 20),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2820,Z6376,Z2820,Z2820⟩⟩,⟨⟨(R u106 Z503 106),Z3850,(R Z7770 u99 99),(R u106 Z503 106)⟩,⟨Z1410,Z4732,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z5515,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z6574 u99 99),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4035 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1536 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),Z5960,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6756,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1025,(R Z4277 u20 20),Z1025,Z1025⟩,⟨Z1837,Z5114,Z1837,Z1837⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6130 u98 98),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3339,(R Z7151 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7180,(R u1 Z8 1)⟩,⟨(R Z1036 u88 88),(R Z4293 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,Z5136,Z1864,Z1864⟩,⟨(R u124 Z2665 124),Z6142,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3635,(R Z7589 u98 98),(R (R Z192 u72 72) u76 76)⟩,⟨Z1278,Z4510,Z1278,Z1278⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5341 u20 20),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2828,Z6386,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z513 12),Z3857,(R Z7776 u99 99),(R u12 Z513 12)⟩,⟨(R u12 Z1416 12),(R (R Z4755 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z5530,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2991 106),(R Z6584 u99 99),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4046 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1557 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2504 49),Z5974,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3179 u64 64),Z6771,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R Z7277 u64 64),(R u65 Z29 65)⟩,⟨Z1095,Z4327,Z1095,Z1095⟩,⟨Z1936,(R Z5204 u20 20),Z1936,Z1936⟩,⟨Z2736,(R Z6198 u99 99),Z2736,Z2736⟩⟩,⟨⟨Z282,Z3691,(R Z7689 u98 98),Z282⟩,⟨Z1329,Z4551,Z1329,Z1329⟩,⟨Z2198,(R Z5378 u20 20),Z2198,Z2198⟩,⟨(R u24 Z2856 24),Z6430,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z560 u76 76),Z3958,(R Z7802 u64 64),(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z4774 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5599,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u124 Z3032 124),Z6620,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4151,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),Z6010,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3233 u64 64),(R Z6848 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z7370,(R u65 Z62 65)⟩,⟨Z1146,Z4385,Z1146,Z1146⟩,⟨(R u103 Z2011 103),Z5238,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2772,(R Z6254 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3762,(R Z7729 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨Z1360,Z4607,Z1360,Z1360⟩,⟨(R Z2241 u99 99),Z5425,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2891 u88 88),Z6516,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z3997 u8 8) u72 72),(R Z7831 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z4795 u8 8) u20 20) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z5678,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3083 124),Z6656,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z936,Z4196,Z936,Z936⟩,⟨Z1735,(R (R Z4896 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6050,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3297 124),(R Z6882 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R Z7531 u99 99),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z4456,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5279,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2789,Z6288,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R Z7748 u98 98),(R u65 Z446 65)⟩,⟨Z1395,Z4693,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5464,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z6552 u98 98),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4016 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1509 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z5805,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u124 Z3099 124),Z6692,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z982,Z4248,Z982,Z982⟩,⟨Z1826,(R Z5084 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6090,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3318,Z7029,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,Z7219,(R u1 Z16 1)⟩,⟨(R Z1040 u88 88),(R Z4306 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1868 u98 98) u99 99),Z5148,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u124 Z2671 124),Z6150,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7598 u99 99),(R u1 Z201 1)⟩,⟨(R u93 Z1292 93),Z4516,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2165 106),(R Z5352 u20 20),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2832 103),(R Z6398 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z525,Z3873,(R (R Z7781 u64 64) u99 99),Z525⟩,⟨Z1440,(R (R Z4759 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z5540,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3015,(R Z6592 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4123,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z5986,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3183,(R Z6805 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7344 u99 99),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),Z4334,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1945,Z5210,Z1945,Z1945⟩,⟨Z2750,Z6206,Z2750,Z2750⟩⟩,⟨⟨Z292,Z3719,(R Z7697 u99 99),Z292⟩,⟨Z1343,Z4567,Z1343,Z1343⟩,⟨Z2211,(R Z5386 u20 20),Z2211,Z2211⟩,⟨Z2869,Z6440,Z2869,Z2869⟩⟩,⟨⟨Z564,(R (R Z3982 u8 8) u72 72),(R Z7807 u64 64),Z564⟩,⟨(R u29 Z1475 29),(R (R Z4780 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z5616,Z2382,Z2382⟩,⟨Z3037,Z6630,Z3037,Z3037⟩⟩,⟨⟨Z920,Z4156,Z920,Z920⟩,⟨(R u80 Z1642 80),(R (R Z4866 u8 8) u72 72),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2525 49),Z6018,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3242,(R (R Z6855 u64 64) u99 99),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7377,(R u65 Z67 65)⟩,⟨(R u24 Z1151 24),Z4416,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2023 103),Z5249,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2776,Z6262,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z342 103),Z3767,(R (R Z7735 u98 98) u99 99),(R u103 Z342 103)⟩,⟨Z1369,Z4618,Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z5438,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2907 49),(R Z6530 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4002 u8 8) u72 72),(R Z7847 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z5707,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3087 124),Z6664,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4208,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1787 u39 39),(R (R Z4903 u8 8) u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6066 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3301 124),Z6987,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R Z7538 u64 64) u99 99),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z4468,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2059 103),Z5302,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),Z6358,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z471 12),Z3825,(R (R Z7753 u64 64) u98 98),(R u12 Z471 12)⟩,⟨Z1402,Z4713,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5479,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6560 u98 98),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4028 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2480 80),Z5858,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u124 Z3103 124),(R Z6700 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z986,(R Z4257 u20 20),Z986,Z986⟩,⟨Z1830,Z5093,Z1830,Z1830⟩,⟨(R Z2626 u99 99),Z6106,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7249 u98 98),(R u65 Z21 65)⟩,⟨(R u29 Z1056 29),(R Z4312 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5163,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2677,Z6158,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7607,(R u65 Z232 65)⟩,⟨Z1310,Z4531,Z1310,Z1310⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z5359 u20 20),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2841,(R Z6412 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z550,Z3878,(R Z7789 u99 99),Z550⟩,⟨(R u124 Z1446 124),(R (R Z4766 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2338 45),Z5557,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3020 u60 60),(R (R Z6600 u64 64) u99 99),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4132,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z5994 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3206,Z6832,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7351,(R u1 Z38 1)⟩,⟨Z1127,Z4364,Z1127,Z1127⟩,⟨Z1966,Z5220,Z1966,Z1966⟩,⟨Z2757,Z6216,Z2757,Z2757⟩⟩,⟨⟨(R Z296 u72 72),Z3735,Z7705,(R Z296 u72 72)⟩,⟨Z1350,Z4583,Z1350,Z1350⟩,⟨Z2225,(R Z5406 u20 20),Z2225,Z2225⟩,⟨Z2877,(R Z6496 u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z3988 u8 8) u20 20) u72 72),(R Z7811 u64 64),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z4785 u8 8) u20 20) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z5624,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3043,Z6638,Z3043,Z3043⟩⟩,⟨⟨Z924,Z4182,Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4872 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6026 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3261,(R Z6862 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,Z7493,(R u1 Z90 1)⟩,⟨(R u24 Z1155 24),Z4426,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2027 103),Z5257,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2780,Z6270,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z346 103),Z3793,(R (R (R Z7740 u64 64) u98 98) u99 99),(R u103 Z346 103)⟩,⟨Z1381,Z4679,Z1381,Z1381⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5444,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u113 Z2934 113),(R Z6538 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4007 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5724,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3091 124),Z6674,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z967,Z4216,Z967,Z967⟩,⟨Z1818,Z5062,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6074,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3305,(R (R Z7008 u64 64) u99 99),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7544,Z141⟩,⟨(R u24 Z1210 24),Z4477,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2067,(R Z5314 u20 20),Z2067,Z2067⟩,⟨Z2817,(R Z6366 u99 99),Z2817,Z2817⟩⟩,⟨⟨(R u106 Z492 106),Z3845,(R (R Z7762 u64 64) u98 98),(R u106 Z492 106)⟩,⟨Z1407,Z4720,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z5504,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2983 124),(R (R Z6568 u64 64) u98 98),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4032 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z5954,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6712 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1019,(R Z4273 u20 20),Z1019,Z1019⟩,⟨Z1834,Z5105,Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z6120,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3331,(R Z7131 u98 98),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R (R Z7264 u64 64) u99 99),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z4319,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5194 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6182,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z255,Z3675,(R Z7617 u64 64),Z255⟩,⟨Z1322,Z4540,Z1322,Z1322⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5369 u20 20),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u24 Z2847 24),Z6420,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z556,Z3882,Z7797,Z556⟩,⟨(R u124 Z1454 124),(R (R Z4770 u8 8) u72 72),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2358 109),Z5582,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3028 124),Z6608,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4144,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6002,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,(R Z6841 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z7362 u99 99),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z4379,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1975 u98 98),Z5229,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2768,Z6238,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3756,Z7716,Z300⟩,⟨Z1356,Z4599,Z1356,Z1356⟩,⟨(R Z2237 u99 99),(R Z5414 u20 20),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2887,Z6504,Z2887,Z2887⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z3993 u8 8) u72 72),(R Z7822 u64 64),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z4789 u8 8) u20 20) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5663,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3079 124),Z6648,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z931,Z4187,Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4890 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6036,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3293,(R Z6868 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R Z7523 u98 98),(R u1 Z100 1)⟩,⟨Z1186,Z4432,Z1186,Z1186⟩,⟨Z2041,Z5268,Z2041,Z2041⟩,⟨Z2784,Z6278,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z415 1),Z3800,(R Z7744 u98 98),(R u1 Z415 1)⟩,⟨Z1385,Z4688,Z1385,Z1385⟩,⟨(R u106 Z2279 106),Z5454,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2953,(R Z6544 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4012 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z4811 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2468 80),Z5759,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u124 Z3095 124),Z6682,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z971,Z4231,Z971,Z971⟩,⟨Z1822,(R Z5076 u20 20),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6082,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u124 Z3309 124),Z7012,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3619,(R Z7560 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z4500,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2083,(R Z5323 u20 20),Z2083,Z2083⟩,⟨(R u103 Z2821 103),Z6378,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 Z504 106),Z3852,(R Z7771 u99 99),(R u106 Z504 106)⟩,⟨Z1411,(R (R Z4751 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z5522,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2987 124),(R Z6576 u99 99),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z776,(R (R Z4036 u8 8) u72 72),Z776,Z776⟩,⟨Z1553,(R (R Z4832 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u49 Z2498 49),Z5962,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6757,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1029,(R Z4278 u20 20),Z1029,Z1029⟩,⟨Z1838,Z5116,Z1838,Z1838⟩,⟨(R u124 Z2659 124),(R Z6132 u98 98),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3341,(R Z7157 u64 64),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41536 ok41536)
