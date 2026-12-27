import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 1153011674626949142) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1144026468625399884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1144037459110920232) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163))) (node (node (lf 1140924423) (lf 3260743) (lf 1153040263003439142) (lf 1140924423)) (node (lf 61026049777679) (lf 810742494416699408) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 138550143057966) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960214593576) (lf 1130533262130511942) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11745353871) (lf 109962102112323) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 6641602571436743295004) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449555) (lf 9298239989218691383372) (lf 16443449555) (lf 16443449555)) (node (lf 140203773452463) (lf 6789149491433807593480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056277933621256) (lf 1144001175226966046) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564851) (lf 7379517371482252951582) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 6124994650483552600078) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597579) (lf 3359007) (lf 7231871364596804927524) (lf 1597579)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 108863463579718) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3391835) (lf 140753461706862) (lf 11476787339)) (node (lf 131403384938639) (lf 1080962874132037648) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 9298167918430513791028) (lf 5167947789) (lf 5167947789)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 131948912074768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 8855247889082935050268) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854691476) (lf 9372081019704308629600) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419347177) (lf 7969876220142187741192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832345237) (lf 900827139401121836) (lf 14832345237) (lf 14832345237)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 738675560972320788) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 9076536752677232869390) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 7305739405685070168100) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 810733698323546128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 9298167914032467279916) (lf 4899528773) (lf 4899528773)) (node (lf 16443547813) (lf 17181925552) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 8707836088069808390212) (lf 80999653353768227677749252)) (node (lf 7717953587) (lf 1080976068271767568) (lf 7717953587) (lf 7717953587)) (node (lf 16040681615) (lf 117659958689846) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 140754334695542) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 900809546141335580) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 8855401011470265925660) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 96767426232328) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1153051256106614792) (lf 16577880275) (lf 16577880275))) (node (node (lf 1843359) (lf 12080930868) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 900815587817930792) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 747682760361295894) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 8707908115977032499214) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 8781623046772594769956) (lf 2617368583)) (node (lf 97318390243469) (lf 1080950779503951888) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 109962840309806) (lf 7047159881) (lf 7047159881)) (node (lf 15638257831) (lf 1130522266879852612) (lf 15638257831) (lf 15638257831))) (node (node (lf 17043571204107) (lf 3342711) (lf 9076861061328427384936) (lf 17043571204107)) (node (lf 64325255864341) (lf 711654505716105244) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583932433) (lf 123158724870216) (lf 7583932433) (lf 7583932433)) (node (lf 69826438324271) (lf 8559955857719852957704) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386419851398) (lf 878297595452440606) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825639465) (lf 1080950779504033822) (lf 3825639465) (lf 3825639465)) (node (lf 1549291054346977352) (lf 1130537656016338952) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023543) (lf 8781388846397831544844) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414891845003001860) (lf 13423108168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564849) (lf 13422362664) (lf 1564849) (lf 1564849)) (node (lf 15101305049) (lf 1130504672546062372) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 972874286468104212) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 972874286602321942) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 14362001475) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953832472922519257092) (lf 1144052852273938472) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 882806693846089784) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 1008900880973791248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12175328511995280900106) (lf 100067638165556) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131957033582820) (lf 140750777180230) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1140973577) (lf 86865915133968) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 8855211860285916020764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443400341) (lf 123159664394326) (lf 16443400341) (lf 16443400341)) (node (lf 1974385) (lf 828759097586679816) (lf 1974385) (lf 1974385))) (node (node (lf 221195) (lf 109962102112296) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130538755796418572) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 7305586271203111387150) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1089541) (lf 3490079) (lf 8707610890496253411364) (lf 1089541)) (node (lf 57728185999369) (lf 16912449603) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736542807803314182) (lf 7896125292435443646508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 127555161251944) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3375457) (lf 1153029269094957112) (lf 1155085)) (node (lf 8781442908838841073806) (lf 918834384642424848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 138550545711156) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 1071986464089030764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 1597456) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 129752774959212) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 1153029265873731592) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (node (lf 1548445) (lf 138549069316126) (lf 1548445) (lf 1548445)) (node (lf 15101305037) (lf 138000521658388) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 1153012773601722382) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 1153022670682914852) (lf 11074117765)) (node (lf 59926403915789) (lf 1080949679992307728) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286983) (lf 138550008840236) (lf 5973286983) (lf 5973286983)) (node (lf 7986815079) (lf 1044936279022436408) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3244397) (lf 1153051260133146692) (lf 112711552835723)) (node (lf 16308936883) (lf 1080981565829988368) (lf 16308936883) (lf 16308936883)) (node (lf 16040845455) (lf 9371954895824997842998) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590605) (lf 6789032397843495747592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 1008895937198424092) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 9298167905236374257692) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 882790748243132424) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 792711609138135052) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 900819991971561526) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 900818886352863272) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1130511268676403222) (lf 1843423) (lf 1843423)) (node (lf 17249067261) (lf 1153052356020912142) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 8707908128071660404772) (lf 4765048839)) (node (lf 130304812884133) (lf 94560953106448) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 112161863598126) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 1130533261996294212) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750411) (lf 3375485) (lf 1153056760509939822) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7584096273) (lf 9372026963314640552008) (lf 7584096273) (lf 7584096273)) (node (lf 16175194347) (lf 7231799291609604079624) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972877333) (lf 918821190502998046) (lf 5972877333) (lf 5972877333)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 15101272265) (lf 140754333794312) (lf 15101272265) (lf 15101272265)) (node (lf 69826975031351) (lf 792724803277864972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229436549) (lf 1135017070347386952) (lf 125906229436549) (lf 125906229436549)) (node (lf 2105533) (lf 1080976068271767592) (lf 2105533) (lf 2105533)) (node (lf 843877) (lf 1044925283906158628) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707908119275567382548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1153022669743390742) (lf 1335429)) (node (lf 1035923583015338118) (lf 1144031961552699459) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758963909) (lf 8264925065921484406828) (lf 13758963909) (lf 13758963909)) (node (lf 1925283) (lf 1130538757541249062) (lf 1925283) (lf 1925283))) (node (node (lf 109960357789828) (lf 3277139) (lf 140749837828152) (lf 109960357789828)) (node (lf 105015240155303) (lf 1144008871808172048) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 112162266251316) (lf 1925323) (lf 1925323)) (node (lf 131957033566408) (lf 1062968269717995608) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1543675923) (lf 98966985670672) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7527055294175667142684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564237461) (lf 9372026971011221946454) (lf 14564237461) (lf 14564237461)) (node (lf 7584194665) (lf 1071953477465128968) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269899) (lf 123158389325864) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 8855355976573503766558) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 96767426281486) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 6125057700878335901710) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 891809494249029668) (lf 4630585349)) (node (lf 10920940896786378424328) (lf 17047249022) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13490512007) (lf 9298077842039919706156) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 130853696135278) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 3514795) (lf 1153049060304551992) (lf 24740957888523)) (node (lf 11879702701) (lf 1144014369366392848) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472097464516) (lf 8265042165009354391606) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016382146554406048989228) (lf 1130538762238869612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537312389) (lf 139646432993296) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957911) (lf 109961632350236) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 698136016694919176) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731804336) (lf 1153030365385375752) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10551960982613777399822) (lf 11678277678) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 810742494416699432) (lf 16980091061) (lf 16980091061)) (node (lf 1810589) (lf 1044920335634071572) (lf 1810589) (lf 1810589)) (node (lf 14093884496544902529086) (lf 1107982274886811662) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 8781532974780047196196) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 86864103194640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 7896017207143898185774) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 1071957876786708536) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3457393) (lf 9076861042636729712710) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 1135030259721961488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528078) (lf 8855355999663247949896) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368016167116) (lf 6051171642093026263048) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488007) (lf 10469531676) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 138548935098396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 972862740790706184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549875) (lf 6051207673089068548108) (lf 16980549875) (lf 16980549875))) (node (node (lf 1368227) (lf 1135007169977540662) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 1008906378532012072) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1107970730551590934) (lf 14967038111) (lf 14967038111)) (node (lf 17249050849) (lf 792723704303091732) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 828759099599945766) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 112155286634512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125705) (lf 8855401021365870575662) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196810) (lf 3506557) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 99517816152213) (lf 819740897712603164) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513271053890682896) (lf 8265105227498765598796) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 132507192058031) (lf 1153003977105915912) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825377289) (lf 1080950779504255006) (lf 3825377289) (lf 3825377289)) (node (lf 1007679) (lf 9297933719155262193694) (lf 1007679) (lf 1007679)) (node (lf 1007709) (lf 698140415009931276) (lf 1007709) (lf 1007709)) (node (lf 135805995245751) (lf 140749300662284) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682161262724) (lf 1008918473160097827) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2105521) (lf 1008923970718318632) (lf 2105521) (lf 2105521)) (node (lf 827427) (lf 1130537657895387172) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 6789140491931134230550) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 9076861016248450646038) (lf 1335431)) (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 98967589650476) (lf 13490495621) (lf 13490495621)) (node (lf 8929278100447367282850) (lf 101166881923128) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80396297311661228071944203) (lf 3539287) (lf 140751985311832) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 11677319184) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315497035) (lf 117659824472116) (lf 7315497035) (lf 7315497035)) (node (lf 15906726059) (lf 140751984877656) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 112163272884240) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 9297942725255005323292) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482261) (lf 9298240000213807661152) (lf 16443482261) (lf 16443482261)) (node (lf 132507192107185) (lf 8560117987306438590472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164998020038606868) (lf 1597480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 7305649321597894688782) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 1098975077108449316) (lf 2483200005)) (node (lf 11611234443) (lf 711654505045000208) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 117659287601196) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 135251742646390) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3260771) (lf 7969885260326791331908) (lf 24740957921293)) (node (lf 131953275027628) (lf 1135017065582231568) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854107422429315212) (lf 112162400469046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1108016360619688046) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 89620666974236) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8855355975473992138780) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 1130485978969063432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852679251) (lf 8707908112678497615880) (lf 7852679251) (lf 7852679251))) (node (node (lf 12819095695) (lf 1144021519413788718) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 963864884028997672) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 141304358953199) (lf 8707691943194918322190) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 95119232770189) (lf 819741997224149008) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 7527091332868290822190) (lf 4899512329) (lf 4899512329)) (node (lf 6912794663) (lf 140754334187576) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707914) (lf 3277173) (lf 9076861052532334362712) (lf 918828892453707914)) (node (lf 29140480991253) (lf 1144046255204073488) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583932489) (lf 8265105225299742343240) (lf 7583932489) (lf 7583932489)) (node (lf 9298226494919463764140) (lf 8559928836122088685576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 819742003734659206) (lf 1144021518205829148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515577) (lf 810734797835272222) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1062934733338279944) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 7231862344203410636812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078370853) (lf 963880277192015939) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 1144014369366392872) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 8560027921910960783380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 140749300875302) (lf 11208417415)) (node (lf 1433647) (lf 327696) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 123156980039726) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 972886381565771846) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 1008892084880736284) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728659) (lf 123158993305676) (lf 1728659) (lf 1728659)) (node (lf 17114718443) (lf 8560027915313891016712) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261038683465875464) (lf 13087522846) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1548467) (lf 7527082316872943042590) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 96767426265100) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 1153051256375050252) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25841275035655) (lf 13691805772) (lf 25841275035655) (lf 25841275035655)) (node (lf 614467) (lf 1144031961552699432) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 138000521805862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 8560027923010472411158) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 792724803948953622) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1080981565829988419) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 16107044904) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 972868789379727398) (lf 1876131) (lf 1876131))) (node (node (lf 2751602697) (lf 3293511) (lf 8707908129171172032550) (lf 2751602697)) (node (lf 11142112669538808283150) (lf 819749693805658128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262138234951729288) (lf 139649654702126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1130534361642156102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 89620666875920) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460757) (lf 6715389547731715719196) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564352149) (lf 138552156323916) (lf 14564352149) (lf 14564352149)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 7527091324072197799966) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130531059214909452) (lf 1810587) (lf 1810587)) (node (lf 1144050110474928310) (lf 792716007318929422) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1335443) (lf 3408159) (lf 7305658340891777351716) (lf 1335443)) (node (lf 31338833158153) (lf 1144046255204073539) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 7896107278036934131756) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 138001998282822) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3490139) (lf 140753864360052) (lf 13624270987)) (node (lf 131404458745999) (lf 12080021520) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315496973) (lf 9371954894725486215220) (lf 7315496973) (lf 7315496973)) (node (lf 68726792478797) (lf 1130537662458789992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 131954482479120) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 98966515908636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070428668052) (lf 138554572243056) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507057856689) (lf 8560172030501967134728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832345229) (lf 918828892922937388) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 9371954882630858309662) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130493676355878932) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 1153011674090078222) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 7969822192339821985828) (lf 11074084997)) (node (lf 1417261) (lf 819740897712504848) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 9371954890327439704108) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1130511270958104632) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 3260777) (lf 1153040265016705092) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 13690830864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040845511) (lf 8855446061760190873654) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091597) (lf 5239505895649074839560) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838921751) (lf 900805692213452828) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 138000521560072) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 5460875833932270125068) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843357) (lf 12080144436) (lf 1843357) (lf 1843357)) (node (lf 8523341871) (lf 1008901980485435432) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 96767426347030) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 1153049057485979662) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 9002983975657512042532) (lf 4764852231)) (node (lf 130304007577765) (lf 10603446288) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286921) (lf 7896125293534955274286) (lf 5973286921) (lf 5973286921)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 25839664226315) (lf 3449251) (lf 9076870070726705397868) (lf 25839664226315)) (node (lf 64324987297813) (lf 7526983236581629083676) (lf 64324987297813) (lf 64324987297813)) (node (lf 7584096329) (lf 9371954905720602493000) (lf 7584096329) (lf 7584096329)) (node (lf 69826438291503) (lf 1153002877594271752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7896026205551422750854) (lf 810734798842003486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 10603528222) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 1107970729612066824) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 9002749775282748817420) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044026257412) (lf 13422362691) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2105535) (lf 1135017065582231592) (lf 2105535) (lf 2105535)) (node (lf 17248821469) (lf 882795697320525860) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 140749300727828) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 140749300744214) (lf 1106053)) (node (lf 127005338427527) (lf 14362894422) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 6641611587432091074604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515))) (node (node (lf 9195012228) (lf 3211601) (lf 972878686393663544) (lf 9195012228)) (node (lf 11142328850567594819598) (lf 1080958476085461008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679563) (lf 109963242962996) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 140754334302278) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140957193) (lf 107212987154448) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482329) (lf 9298167937122211463254) (lf 16443482329) (lf 16443482329)) (node (lf 62129856946281) (lf 972874285662797832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286299) (lf 109964249595944) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 7896107270340352737310) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 140747891376140) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 7969669057857863204878) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3522847) (lf 1153012775078117412) (lf 872488965)) (node (lf 10920724715757726105608) (lf 16913031292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 8265060173910305767468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 138004279984232) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3408225) (lf 7969885253729721565240) (lf 15944059559947)) (node (lf 8781505959783715651726) (lf 963870381587218448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 139650057355316) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1130534364192292972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537312403) (lf 138549404860432) (lf 10537312403) (lf 10537312403)) (node (lf 93696104703966975552176150) (lf 8264961085922410414108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 17181925403) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014896) (lf 7969885227341442498568) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10551816850382935736334) (lf 1135014320024813612) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2072765) (lf 139648580960286) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 828747553519894548) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 828759097989333006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 10469212176) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 139649520484396) (lf 7047028807) (lf 7047028807)) (node (lf 7047274567) (lf 1130531062167699512) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3162479) (lf 8560262136579375169606) (lf 95118293049477)) (node (lf 12282388627) (lf 14362001424) (lf 12282388627) (lf 12282388627)) (node (lf 130856783528134) (lf 131953610063926) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590573) (lf 7231754255613330292744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 1008913529384468508) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 131951865233436) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1130511267736879112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 6789041407241773760524) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 918834384642531382) (lf 352291) (lf 352291)) (node (lf 1564831) (lf 1008905279020367912) (lf 1564831) (lf 1564831)) (node (lf 17114603743) (lf 1044920335768289302) (lf 17114603743) (lf 17114603743)) (node (lf 17249067249) (lf 6051207677487115059220) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1153049058962374692) (lf 9597689991)) (node (lf 130303739076749) (lf 95660598951952) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 9298077843139431333934) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1071964473856475204) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 774704900767809564) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513271053890715720) (lf 138551887888456) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507192090799) (lf 7305586267904576503816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825393673) (lf 918841536971112478) (lf 3825393673) (lf 3825393673)) (node (lf 1007677) (lf 7895981169550786134046) (lf 1007677) (lf 1007677)) (node (lf 123159866687688) (lf 698136016963354636) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798700558169410289718) (lf 828759097855115276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 810742502000967812) (lf 1144024264971190339) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1515697) (lf 13690830888) (lf 1515697) (lf 1515697)) (node (lf 876645) (lf 1130531060825522212) (lf 876645) (lf 876645)) (node (lf 3416479) (lf 9076861015148939018260) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 8560172038198548529174) (lf 1597573)) (node (lf 1035927981061849222) (lf 1144031966183538774) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 95669054717996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 140754334040102) (lf 1990851) (lf 1990851))) (node (node (lf 13422895238) (lf 3408215) (lf 972885283463430212) (lf 13422895238)) (node (lf 97318524477583) (lf 819750793317302288) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 9298077846437966217268) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 1130533263338471512) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 109955995164688) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 16443449493) (lf 138552827412566) (lf 16443449493) (lf 16443449493)) (node (lf 1657386792662171752) (lf 140749300629512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1286173) (lf 131952334995496) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 112160789856286) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 138000521609230) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 792723703900438542) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 972874287541846052) (lf 1409392645)) (node (lf 1400875) (lf 1144052854756982908) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 9371864818334892130348) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 138004682637422) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3539297) (lf 9076861034940148318264) (lf 42333143932939)) (node (lf 132503030849709) (lf 918844280247222288) (lf 132503030849709) (lf 132503030849709)) (node (lf 990904631520952460) (lf 109963377180726) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 140753327317100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147990677) (lf 139651063988240) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669491) (lf 9298059818845317169180) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 1130481580922486792) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011597586608) (lf 8560262102494514708488) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10671546511) (lf 1135002771931029550) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 819749693805658152) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1130531059751780372) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 140749300678670) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 9076680879959936892964) (lf 7231862348606289805445)) (node (lf 11068532865973856010252) (lf 774706000279355408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 8264952088618760306734) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1130534360702631992) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907278172292) (lf 3482023) (lf 1153051260267364422) (lf 774704907278172292)) (node (lf 1482805) (lf 1144037459110920208) (lf 1482805) (lf 1482805)) (node (lf 130856783495310) (lf 112163608428616) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368016167084) (lf 6124958618387998687240) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 139648446742556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1130522262853320712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 6125057699778824273932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 1144014369366499382) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 1080963973643681832) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 140747891458070) (lf 2089183) (lf 2089183)) (node (lf 17248952545) (lf 6789140490831622602772) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 882802295128490022) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 117653515862032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 117659421818926) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227529) (lf 140750642962500) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9961448981879765196806) (lf 3539325) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322573477) (lf 900805692213231644) (lf 134702322573477) (lf 134702322573477)) (node (lf 12470512451469747699730) (lf 8855401037858544992332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17114734831) (lf 6125057697579801018376) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972860937) (lf 1080971123556745246) (lf 5972860937) (lf 5972860937)) (node (lf 417835) (lf 7527055295275178770462) (lf 417835) (lf 417835)) (node (lf 761883) (lf 738675560435449868) (lf 761883) (lf 761883)) (node (lf 140204310323415) (lf 1153022669072302092) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 1080976068271767619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153025970829459632) (lf 1080981565829988392) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 843843) (lf 140754334023716) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 7231862349700968775702) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 1153056754604359702) (lf 1597575)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 9297969755648862617644) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 138001058758712) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3211609) (lf 140753059053672) (lf 9597722763)) (node (lf 131403384971431) (lf 1135002771930857488) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167996941) (lf 9298122882434240004148) (lf 5167996941) (lf 5167996941)) (node (lf 16040943819) (lf 140754334449752) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 117653516083216) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 9371729701549977747484) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443285653) (lf 9372026976508780085344) (lf 16443285653) (lf 16443285653)) (node (lf 141303419363561) (lf 8707691939896383438856) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10478164998020038606860) (lf 138549404860456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050138345532) (lf 7969732108252646506510) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 1107982276363206692) (lf 4630683653)) (node (lf 15772000427) (lf 85764591550480) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 9298122878036193493036) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 138005219508342) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3309923) (lf 8560181070686570725444) (lf 42333143965709)) (node (lf 1466419) (lf 1144024264971190288) (lf 1466419) (lf 1466419)) (node (lf 1062970472097415308) (lf 9298077847537477845046) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 1130538762373087342) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080563219) (lf 878296495806578716) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 112160655638556) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 738675560167014408) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 9076842994153359736840) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014031999119) (lf 918833285130903604) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 1008900880973791272) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1130537656821645332) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953183) (lf 9076626824669780443150) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 130303739125925) (lf 900806791724777488) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 7896026214343152943150) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 891820488761327684) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 1153056759033544792) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 16912449552) (lf 64324987412517) (lf 64324987412517)) (node (lf 5167980561) (lf 8855401035659521736776) (lf 5167980561) (lf 5167980561)) (node (lf 9298240007367613317292) (lf 1152999579059339272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963857191810515078) (lf 86865915215902) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 900806791724859422) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288983) (lf 1130533257969762312) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 7305649320498383061004) (lf 16980549813) (lf 16980549813))) (node (node (lf 29140078338053) (lf 963880284506996808) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819308721) (lf 918844280247222312) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401457348696) (lf 96768030367780) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 1153011674492731412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 25841409253391) (lf 138546786926608) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 9298167915131978907694) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 1130522267014070342) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 10469310492) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 9298167931624653324364) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 8707601867903835865096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056275651919880) (lf 1134996726899245086) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 138000521592844) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 6051198666989325418510) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 56628003282983) (lf 1135019264605519939) (lf 56628003282983) (lf 56628003282983)) (node (lf 680003) (lf 1080987063388209192) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 828753601303609382) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 8707601875600417259542) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 1153012774138593302) (lf 90119)) (node (lf 88859811120685952352403462) (lf 1080981571400237142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 16912449576) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351))) (node (node (lf 4899086345) (lf 3342663) (lf 1153049059096592422) (lf 4899086345)) (node (lf 11142328850567594852390) (lf 900814488306286608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296258696) (lf 7527091336166825705524) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 1130537660177088582) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 85766403489808) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 7527046286976412385308) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400389) (lf 139651667968076) (lf 16443400389) (lf 16443400389)) (node (lf 17114718383) (lf 8707610875103090622472) (lf 17114718383) (lf 17114718383))) (node (node (lf 237595) (lf 94568939094056) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 7896026205547059920926) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1062934733606715404) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 6789077437138304417806) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3440927) (lf 7969741127546529169444) (lf 1597587)) (node (lf 57728185999397) (lf 1144046259834699888) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858498) (lf 8265042159511796252716) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 118759068229720) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3539291) (lf 7969876246530466807864) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 1135006070465789968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 131953475846196) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 1130538761970434152) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1946329107) (lf 1335312) (lf 1946329107) (lf 1946329107)) (node (lf 93694038668630720082395158) (lf 9297969746852769595420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269451923604) (lf 139654083887216) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419347121) (lf 8707745983091911983112) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506572181645) (lf 918841537910636588) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548469) (lf 131951999451166) (lf 1548469) (lf 1548469)) (node (lf 8389369885) (lf 747682760227078164) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 792724803412082702) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 8560118002699601379364) (lf 13221568645)) (node (lf 24741897609229) (lf 900805692213133328) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 131952938975276) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1130512370469748792) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3309929) (lf 9076843027138708570180) (lf 95118293049483)) (node (lf 12282405043) (lf 1135019264605519888) (lf 12282405043) (lf 12282405043)) (node (lf 14966907023) (lf 123157516910646) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091565) (lf 6051162634893771505672) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327059) (lf 900827138327379996) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418967) (lf 8855446047466539712540) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 828747552714588168) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 5534662810227242549260) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033680028) (lf 1135006070465912884) (lf 15033680028) (lf 15033680028)) (node (lf 8523341855) (lf 1135002771930857512) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 138000521674774) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 9076861011850404134926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 9076770951952484466724) (lf 2617434119)) (node (lf 130304007577741) (lf 1134993975837704208) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028745) (lf 8265060175009817395246) (lf 7047028745) (lf 7047028745)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047))) (node (node (lf 25839664226311) (lf 3187075) (lf 9076897092324469669996) (lf 25839664226311)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510157841) (lf 131954818023496) (lf 6510157841) (lf 6510157841)) (node (lf 13503521126143666995246) (lf 792716006916276232) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675913) (lf 900809546275553310) (lf 1543675913) (lf 1543675913)) (node (lf 12416630964) (lf 1134993975837786142) (lf 12416630964) (lf 12416630964)) (node (lf 14564384969) (lf 1130538755527983112) (lf 14564384969) (lf 14564384969)) (node (lf 65428660084791) (lf 9076536751577721241612) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548473) (lf 1144024264971190312) (lf 1548473) (lf 1548473)) (node (lf 17248821465) (lf 1130511269615927332) (lf 17248821465) (lf 17248821465)) (node (lf 3318163) (lf 1153022669609173012) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 7231952421693516349462) (lf 1138821)) (node (lf 819750800901554310) (lf 1135024762163740739) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940559313576148996) (lf 7527055302971760164908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891))) (node (node (lf 109960357789828) (lf 3244369) (lf 1044936280431722552) (lf 109960357789828)) (node (lf 97318524510375) (lf 11543085072) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 8265060178308352278580) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1044953871208480856) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1224988445433233416) (lf 107213926793232) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002839869819446395028) (lf 9371720694350722990108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832836757) (lf 9371954913417183887446) (lf 14832836757) (lf 14832836757)) (node (lf 7584211053) (lf 1044931879700856840) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302683) (lf 112163272884264) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 109961766567966) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 140754333827084) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 8559964868217642598414) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 828759099465728036) (lf 1409359877)) (node (lf 10920940896786378440740) (lf 17046986878) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430052551) (lf 8855355984270085161004) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 129754184507500) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582155) (lf 3440993) (lf 1153040264211398712) (lf 24740152582155)) (node (lf 8781505959783715618958) (lf 1080963973643681808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9372080995515052818484) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429613) (lf 1130537662727225452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147925139) (lf 138546787147792) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 100066027552796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 698134917183275016) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 8560181037701221892104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960965571011592206) (lf 1144021519279570988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 1130504671472320532) (lf 1810637) (lf 1810637)) (node (lf 69826975227999) (lf 972874286065451022) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 7969876235535350530084) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 1134992876326060048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4899528713) (lf 9372080991117006307372) (lf 4899528713) (lf 4899528713)) (node (lf 7047274535) (lf 1062950677531951160) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3244399) (lf 8707836089169320017990) (lf 112710479093893)) (node (lf 16308953267) (lf 1080987063388209168) (lf 16308953267) (lf 16308953267)) (node (lf 122059348295822) (lf 138550679928886) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307497500845) (lf 8707493781512778776584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 1080971123422527516) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 9298239962830412316700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 891797947497889800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329300533) (lf 6051198665889813790732) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 417827) (lf 12215148598) (lf 417827) (lf 417827)) (node (lf 2089151) (lf 1135006070465789992) (lf 2089151) (lf 2089151)) (node (lf 1827031) (lf 1130531059885998102) (lf 1827031) (lf 1827031)) (node (lf 17249067233) (lf 792716007721582612) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9076861023945032040484) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 100059182333968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 9371864819434403758126) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1130534361507938372) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 3416479) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740181) (lf 783712100156768284) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256455483408) (lf 139651399532616) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 140203907735783) (lf 8559964864919107715080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5972877321) (lf 963857187447791646) (lf 5972877321) (lf 5972877321)) (node (lf 516147) (lf 8264916051025648255006) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1130481581190922252) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 972874285931233292) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026919682631049378) (lf 1144024269602144328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17248493745) (lf 1135019264605519912) (lf 17248493745) (lf 17248493745)) (node (lf 942181) (lf 1062939682415673380) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1153029266813255702) (lf 1138823)) (node (lf 8486322024707295297670) (lf 15033172003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 101166881374235) (lf 1990819) (lf 1990819))) (node (node (lf 13422895236) (lf 3424599) (lf 1044953872617767000) (lf 13422895236)) (node (lf 131403519221927) (lf 1008901980485435408) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 8265105214304626065460) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1071975468972752984) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570224147) (lf 109964249595920) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 8855220867485170778140) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482309) (lf 139652339056726) (lf 16443482309) (lf 16443482309)) (node (lf 132507192107241) (lf 7231952413996934955016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478020865789331144716) (lf 131954482479144) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 828740405016592398) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 6789140487533087719438) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 1044931881579905060) (lf 2483134469)) (node (lf 3154485291) (lf 1144052852273938499) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 134152231018612) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582149) (lf 3162467) (lf 1153051259327840312) (lf 24740152582149)) (node (lf 16174686383) (lf 1080973869248479248) (lf 16174686383) (lf 16174686383)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 140754334613612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12147925125) (lf 734173611149213724) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 7896125283639350624284) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 698139315229851656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 8707836055084459556872) (lf 1990771) (lf 1990771))) (node (node (lf 12819095703) (lf 1135014320159031342) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 900814488306286632) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1062934734143586324) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544365527102) (lf 7231952417295469838350) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1153029267752779812) (lf 1105927)) (node (lf 97318390292645) (lf 783713199668314128) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 98967723868206) (lf 5973286981) (lf 5973286981)) (node (lf 7986798663) (lf 1130537659237564472) (lf 7986798663) (lf 7986798663))) (node (node (lf 918820095354028164) (lf 3178869) (lf 8707908156658962727000) (lf 918820095354028164)) (node (lf 31339638579237) (lf 16107044880) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 9298077857433082495048) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8855504637150434525356) (lf 792711608869699592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 774706000279437342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1044920334828765192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 792723703766220812) (lf 16443662517) (lf 16443662517))) (node (node (lf 1466531) (lf 918844280247222339) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 12214255656) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 140754333909014) (lf 1826975) (lf 1826975)) (node (lf 1157564759124345056) (lf 7231862348601457147924) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 972874287676063782) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 123151745089552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 9298122879135705120814) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731139051561) (lf 140750642700356) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 918820090991149084) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761491) (lf 117661435084876) (lf 1761491) (lf 1761491)) (node (lf 140203907735727) (lf 792723703497785352) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5973155861) (lf 10940039198) (lf 5973155861) (lf 5973155861)) (node (lf 94905178124558540946620442) (lf 8264925058224903012382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 1130493675819008012) (lf 1007711) (lf 1007711)) (node (lf 140204310323383) (lf 1153040261258608652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 14362001448) (lf 565315) (lf 565315)) (node (lf 876611) (lf 96768163627035) (lf 876611) (lf 876611)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 792724804888477732) (lf 1204363)) (node (lf 31338833174537) (lf 1135030259721961507) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931077) (lf 7527091331768779194412) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 107763951951940) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3277145) (lf 1108015262517346412) (lf 11476770955)) (node (lf 131403384971407) (lf 1144009971319816208) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241755205) (lf 8855446060660679245876) (lf 6241755205) (lf 6241755205)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 117660831105040) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 7527082315773431414812) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854691524) (lf 138553498501216) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507192074417) (lf 1153022668803866632) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663780156267462668) (lf 878297596391964716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 8855446048566051340318) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130533258372415502) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 8560027918612425900046) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 140749300858916) (lf 4630814725)) (node (lf 11745452171) (lf 774704900767711248) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 8855446056262632734764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 17181311003) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3178857) (lf 1153030369411907652) (lf 42334217707533)) (node (lf 3691421747) (lf 963882476215304208) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 8265105215404137693238) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091621) (lf 140754334629998) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080563207) (lf 783712101566103580) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669479) (lf 9298077833243826683932) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 747682759421771784) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 1153049057083326472) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140077751713934) (lf 1008905279020367907) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1135001672419213352) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 140754333892628) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 1153022669206519822) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 8560262117887677497380) (lf 4764803079)) (node (lf 130303739125901) (lf 918821190502694928) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 8264961095818015064110) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707908) (lf 3162487) (lf 8781713156148537688168) (lf 918828892453707908)) (node (lf 31339638464533) (lf 17046683664) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096333) (lf 117661166649416) (lf 7584096333) (lf 7584096333)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851410) (lf 774706001822973982) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655861) (lf 918821190502776862) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 1130534357481406472) (lf 5973401673) (lf 5973401673)) (node (lf 16443547829) (lf 7969732107153134878732) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894341157) (lf 1080973869248479299) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564857) (lf 1008916274136809512) (lf 1564857) (lf 1564857)) (node (lf 15101321433) (lf 138000521789476) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 792724803814735892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 61026049810447) (lf 139646432772112) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044953874296258756) (lf 9371954891426951331886) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282128667113555558440) (lf 1130531063107223622) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 1134992876326158364) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 1153011673687425032) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056277933637652) (lf 1134993975838007326) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130504670935449612) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 6789068429939049660430) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88858040197222780681601030) (lf 1135019269370642508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 15033172008) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1130504672680280102) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 8781388851895389683734) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3375377) (lf 828759098526203926) (lf 548871)) (node (lf 100617059360903) (lf 14362632278) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755778) (lf 17046683688) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887))) (node (node (lf 4899282953) (lf 3244363) (lf 9076861025044543668262) (lf 4899282953)) (node (lf 11142328842320922066958) (lf 918828887084204048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044953874296242312) (lf 8264961099116549947444) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 1130538759688732742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973581) (lf 107212852920336) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14161584277) (lf 8855446079352376918102) (lf 14161584277) (lf 14161584277)) (node (lf 9372026984762366017710) (lf 1153012773199069192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 98966985670696) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130533258238197772) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 7231799294908138962958) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 16912769148) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 109962706092076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 138003206242392) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8560172056890246201400) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 1144013269854748688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 9372026952319524274228) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 140754334580840) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3557007381) (lf 548880) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 9371756723147742019612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854576788) (lf 139654889193596) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303419314353) (lf 9076680864566774104072) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8117414155484147122316) (lf 11544059948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548461) (lf 9372026940224896368670) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 96767426330644) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 6789149494732342476814) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 8707691955289546227748) (lf 10000375941)) (node (lf 33538124849165) (lf 1008892084880637968) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 972878684984377400) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3342697) (lf 9076861041537218084932) (lf 112710479093899)) (node (lf 12148170899) (lf 1144026463994478608) (lf 12148170899) (lf 12148170899)) (node (lf 16040648847) (lf 9298167919530025418806) (lf 16040648847) (lf 16040648847)) (node (lf 132507057627309) (lf 792710509358055432) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984211) (lf 918841536836894748) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 123155772080156) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1130504670667014152) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056519836713138) (lf 6051171644292049518604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 1144013269854871604) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 1144009971319816232) (lf 1564855) (lf 1564855)) (node (lf 15101321431) (lf 828747553654112278) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002353) (lf 1153051256509267982) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 1153040262869221412) (lf 4764917767)) (node (lf 103915460010125) (lf 1144001175226662928) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 8855355985369596788782) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1062957274601717828) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 3219847) (lf 1153056760375722092) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583899665) (lf 9298239987019668127816) (lf 7583899665) (lf 7583899665)) (node (lf 140203907735787) (lf 6789077433839769534472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825393685) (lf 900806791725080606) (lf 3825393685) (lf 3825393685)) (node (lf 516157) (lf 1144001175226744862) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 140747891343368) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162455) (lf 1153011673955860492) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229502117) (lf 1135017065582231619) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548465) (lf 1008918473160097832) (lf 1548465) (lf 1548465)) (node (lf 1153045214564942040) (lf 972867689868099620) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326211) (lf 1153040261795479572) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 9076626829067826954262) (lf 1204357)) (node (lf 1035927981531652258) (lf 1135024766928781398) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940561512599404548) (lf 7895990184446622285868) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315))) (node (node (lf 109960357789828) (lf 3162451) (lf 1062950678941237304) (lf 109960357789828)) (node (lf 131403519221931) (lf 1135001672419213328) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 8855355988668131672116) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 1130531064315183192) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1204243) (lf 107214061027344) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 6641611578635998052380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449541) (lf 131955757547606) (lf 16443449541) (lf 16443449541)) (node (lf 7584211049) (lf 1062946278210371592) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269907) (lf 123156241842216) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 8265060166213724373022) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 1153003977508569102) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 882802294994272292) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 17046683715) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15503794375) (lf 112161729380396) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 138004548419692) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3490145) (lf 8707908139066776682552) (lf 42332338626571)) (node (lf 8781505959233624260750) (lf 12214255632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 7896107283534492270646) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1108015261108060268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 138551552344080) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 8855337961075482624028) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 1130480481410842632) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011731837104) (lf 8707754990291166740488) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10551960982613777399830) (lf 918841538044854318) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 783720896249823272) (lf 12685058205) (lf 12685058205)) (node (lf 2072797) (lf 1130511268542185492) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529118) (lf 1044931880103510030) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1144000075715018768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745223) (lf 7527082325669036064814) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 1130533261190987832) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3285391) (lf 1153040265150922822) (lf 112711552835717)) (node (lf 16308920467) (lf 15033171984) (lf 16308920467) (lf 16308920467)) (node (lf 130855441318030) (lf 9372080996614564446262) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 5534662808028219293704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 10940022812) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 9372026939125384740892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1130512367248523272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1675403390463279156) (lf 792714907673067532) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 900819985864507432) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1062934734277804054) (lf 17114587351) (lf 17114587351)) (node (lf 17249050865) (lf 1153003977911222292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1153051257985663012) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 109955994943504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906183) (lf 8265105211006091182126) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1130537660042870852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 810733698323644444) (lf 134702591025331) (lf 134702591025331)) (node (lf 1513271052548505616) (lf 9372081006510169096264) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16175194343) (lf 9076473698983914684424) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155863) (lf 1008913529518686238) (lf 5973155863) (lf 5973155863)) (node (lf 516123) (lf 94568603549726) (lf 516123) (lf 516123)) (node (lf 761939) (lf 1130484879725854732) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 1062946278478807052) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026915284114751620) (lf 963882476215304259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 2105529) (lf 1144026463994478632) (lf 2105529) (lf 2105529)) (node (lf 827459) (lf 1071946881670430756) (lf 827459) (lf 827459)) (node (lf 3482023) (lf 792723704437309462) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1153040261929697302) (lf 1204359)) (node (lf 31338833174565) (lf 15033720928) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369576645) (lf 8264952087519248678956) (lf 15369576645) (lf 15369576645)) (node (lf 1597603) (lf 101166882185272) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3490135) (lf 1062968271127281752) (lf 1006739467)) (node (lf 131403519221903) (lf 1080959575597105168) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996997) (lf 8855401024664405458996) (lf 5167996997) (lf 5167996997)) (node (lf 15906726091) (lf 1130534362850115672) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 112155286855696) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832672917) (lf 131956428636256) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363565) (lf 7969822176946659196936) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10478164980977407000588) (lf 1335336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9371864810638310735902) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130511268139532302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 7231862345302922264590) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 1071953479344177188) (lf 4630618117)) (node (lf 11745468587) (lf 1144052856904466556) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 8855401020266358947884) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 138005085290612) (lf 15638241445) (lf 15638241445))) (node (node (lf 42332338626565) (lf 3228003) (lf 1153052358839484472) (lf 42332338626565)) (node (lf 16174686381) (lf 13422362640) (lf 16174686381) (lf 16174686381)) (node (lf 1062970472097464460) (lf 8855355989767643299894) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 1099009161364930670) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733704834072708) (lf 878288799225069596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 8265060165114212745244) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 698140414741495816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 1153040260990173192) (lf 7986913395) (lf 7986913395))) (node (node (lf 14966579351) (lf 1144009971319988270) (lf 14966579351) (lf 14966579351)) (node (lf 16980091037) (lf 918828887084204072) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1130533258775068692) (lf 16980353181) (lf 16980353181)) (node (lf 115457101795695841518534718) (lf 8560117990604973473806) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 97318390292621) (lf 810734797835190288) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 9297969756748374245422) (lf 7047028805) (lf 7047028805)) (node (lf 7986798631) (lf 140749837656120) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 3228021) (lf 1153049062452035672) (lf 918828891447050372)) (node (lf 64325255864371) (lf 1135039055815114768) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510190665) (lf 9371864833728054919240) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007368015970476) (lf 6789041405042750504968) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782145159) (lf 1144003926019784732) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 783713199668396062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1130531058946473992) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 6789140486433576091660) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 1135007169977434152) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 747687708499165220) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 7969732111551181389844) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 1044931881714122790) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 131948911853584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 8855446057362144362542) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 140754334285892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447589) (lf 963856087935942684) (lf 103916265447589) (lf 103916265447589)) (node (lf 1990867) (lf 8855446073854818779212) (lf 1990867) (lf 1990867)) (node (lf 16175194287) (lf 6789140484234552836104) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155849) (lf 10603749406) (lf 5973155849) (lf 5973155849)) (node (lf 1564861) (lf 95668115193886) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 1130494775330652172) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 9076861010750892507148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 13690830915) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 1135024762163740712) (lf 581699) (lf 581699)) (node (lf 942147) (lf 96768164585510) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3522845) (lf 6789149506826970382372) (lf 1335435)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369543813) (lf 8264961094718503436332) (lf 15369543813) (lf 15369543813)) (node (lf 7852597349) (lf 138001864065092) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3359067) (lf 140753327489132) (lf 13624254603)) (node (lf 131404458746023) (lf 1008905279020367888) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315497029) (lf 123157382692916) (lf 7315497029) (lf 7315497029)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 123158389325840) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 8264952078723155656732) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679371776148) (lf 139653010145376) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303419363505) (lf 7305793433487435923464) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537312397) (lf 900814494413422636) (lf 10537312397) (lf 10537312397)) (node (lf 4094009373) (lf 123155906297886) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 140754333843470) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 8781388847497343172622) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3408169) (lf 7231952429390097743908) (lf 9463472261)) (node (lf 15772016811) (lf 783712100156669968) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 123156845821996) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 17181311131) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3211625) (lf 8560262135479863541828) (lf 42334217805837)) (node (lf 3557187603) (lf 1008918473160097808) (lf 3557187603) (lf 3557187603)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 140754334679156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 878297595318222876) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 9371864809538799108124) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1130494775062216712) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 9076861008551869251592) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302685) (lf 1008905279020490804) (lf 1302685) (lf 1302685)) (node (lf 8523341879) (lf 1144008871808172072) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 738675561106538518) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106302) (lf 1153040261392826382) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 8707836070477622345764) (lf 1543626759)) (node (lf 103915728511141) (lf 1008893184392282128) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 100067235512366) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 972885282054144068) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3252619) (lf 9003074085033454960744) (lf 1171471)) (node (lf 64325255864357) (lf 1144052852273938448) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510190609) (lf 9371909869724328706120) (lf 6510190609) (lf 6510190609)) (node (lf 69826572574767) (lf 6789068426640514777096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 878296495940796446) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 1008893184392364062) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 1098963530357309448) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 8560027917512914272268) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88255274378863047984037892) (lf 1080973874818842696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248542905) (lf 1080973869248479272) (lf 17248542905) (lf 17248542905)) (node (lf 17248821471) (lf 828752501791981604) (lf 17248821471) (lf 17248821471)) (node (lf 3227907) (lf 828759098391986196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1153022670817132582) (lf 1122313)) (node (lf 34637770711055) (lf 783720896249823248) (lf 34637770711055) (lf 34637770711055)) (node (lf 972888033719779464) (lf 131953073193006) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960348811304) (lf 1062958374113345606) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 1144000075715117084) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352197) (lf 131955086458956) (lf 14564352197) (lf 14564352197)) (node (lf 17114718439) (lf 792724803009429512) (lf 17114718439) (lf 17114718439))) (node (node (lf 1261056277933637640) (lf 1135014319085289502) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056381) (lf 9297969747952281223198) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 6051207674188580175886) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811120685952419553314) (lf 1144026463994478659) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 1135030259721961512) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 9076536757075279380502) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p37341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49862358686a4bf0cf4109525d8c6a1a3292dc80d1045496611f8394a36f46dc43852578062154a92ac1c90cb2080a929c66122f5494632a91c8a49f0744109524d805a4722925c3f703921964101842b062614a43c051d78f7219640e483f723ae1dfc30685290e0e10ac13c9249910648dc100524790d622148e1524587ee1954295842aa4870a542f6524189ea155291fc5e50ad548f60a1842aa47744dc43e522391ce488a91cc77f0f02198c8c45237914e20ea91ad1e310dd48ce33187b923ae48c63068706a45f099425780d6a45b48a433e522b885248a68d388bc8aa70fd4315840c884f0fdc21345518aa216142a9522789ea153a912c73b0c7e1862911c87108194886023819f23a5487e191920a8fef1954299842a86ab229c3fb435386a60e041aa521d8c661a328cec1c72339482e0e4920aa437010c90cc0710121485e0e48319043e080c8da867ea42b03ac909c839100b237c40252118a8210f2907c00f00160562906c00b02b5482e326806504050c4623d8092861b0c441bc830ca413061c3c485bd078a1ecc87b81aea40f1734216854aa26b01f489a513f87ae44fa0b0c03f0116005406b415d82c2005c0ae5205839e01240f552038916133236dc117026d1b5e36d85fd0dad48063c385a1017a4634357825123ff23bc423c8d3108d47f626984cb0146040a8fdc64b0cf947e611a8288a3ef190c0f945078a0e165a8fac09b01a50ce619c8333072947ce1e7834ca3e3185401351ef822e056a8f6c5fb23d717f438348fd85121e2447e51e9817a2cda8f3c86b118d479631d9124a3c7239443d842883bf071c01a824903bd478639d91d6a3bf04cc18551dd8136040a8edc09b01ad1e0e88a83950e860b423bfc77f0c0e1e0a8c5c3c9231521a61ba886d10d1476619488fb10bb238c42e51d78cc61ee43be51d584de09dc11c80d4a3a7026c06a51d18322062c06a51cf89ee1d1a8e6c1d30472009a8e5c7b90e0d472602e91b0a38f0c6410151c5803218628e1c65908530fdc21451c187ee01a421548d9919e23628dfc2c5072946f60e886670c3146ee45a87f28233046409b51b98cce01bc108482f811220bc8dbc8e70fe946d645a88bca367469c44451b187ee10a48d7c08910f623943f951ad88ca112c6a74e55846e0a926ddce5505ba36ea8d5c705020613328d4c6190f1e1d042cb48eb8cb61a22092c125001220b447287d68fd723ac3f588ab0bb51e562ce879488170fd4205442587ee10928d3c8e510f5469618c8bcea347071c0ef47978f0e1e5a8d0c06d01191e563c387948e7b1e3c39e519f87ea188422b840a8e7b1cf42cb519d85ba188c01c81e0a337188422d867ca33308dc0508102a32f1d6c3d240dd8bae0f643e140d981b2003406e51958b5a104425951938f1a173c3bb87c0a323061c1de813f035d463e3ab87510c3146361d086af0f351e9e3c683cd0b961f343e08663075616ac3d386950fb946262e59188a31708dc15882aaa3131e343e69187879a1f0a8c2c5370fda20928c1c5b30f4d1f763c587a50f4e1cec31c8618812b073c021864105fa07c2049c0950016024a3edc0090fba1f6a8c0c8f51151204e4718812a2ff0f5c3e2517d8c46077a8bdc1d10676084a8bcc3d30f7d456629f843c8a2b141428a85968bdb074433082108533028414c8102800f1dac2f6867c8003001c0009158a2ef0b341ca51758b5a12da8b9c2c5069d45c60d98103003a056a8b7d0ef167645b605e8b0aa2d7045c0af47c58f1a1f128b4c3fd039e0144013516789ea165a8b2c5ad0b2d236e8b1867c9197239446547e58fca236a8b1d15b117d458632180510841457e4538876a2bb06cc0ac801d0205456e473882e90671cec3c047e98fd220ca053c191014d0a46148828d07294566310867d224e103244ec8cf1139455e2d49143891612ca410d1431041455636e82aaa2a718f436a5151a0160fbc803514f8cd6084a8a6c705228d452e08e8158a293045c0ac5147891613428a2c1010555450e47b88a8825704c40958026a28316b428f513f8f1a174c38287c2842b07443368214896b1b1c25a47ff91be1ffa464c8df119144f689e8d190d8e310289ec6c30d9e30f289dc5a9096544e63c587a6a26f239c43851358cda084a899c80d115521164768844912f43ec45548959162225a3f6c7ed112944c643b88a7106144be2d984b8a25b0e9c889489b90e2239c44d47bf8f1a1efa895c0070002188420591298cfa449e43888e7117d449634a86d2a24708dc15351218c661d7c30386868d2314242cb468f8d1e17ec348511fa1e623c288ec0a90d42444a88dc6630ef9234609a841d0a4d1fbe3f788d0a2170e7c885511991ea23a288bc389055d44560e981d50729444e11b8272a2071e2c1da86cf0f51205e3c39102901b23b440b47f18fe2203242ac8ed10a9444620084030b2d443e09187490a4144363548250a2171694354879aa2130b14883c237075a0e52882c1850b4a0662881c5a50f31440641688b591ca20d23ecc7d9116a17e247ec7b511fa213e469884e909723dc42550ff822e009a87ec4f50a4143ee47688eaa1f323dc41050f791fe20a6458882891eb23dc47a50f5875a09ba879c7f1103943c640b88ed101143be8778c2f01762a32877c0b9017e2b0a876c69f071e165a875c4910995) (ReplayFast.packedGroup 6 0x13327d0d14f1f4144a625080370c4244a48cf519781de484c100518d910a20f4100517da06a087c80e5171852a4576333821091ef15ec47b510d8b92480a885c66d087943b632f843c91ef15fc26648ed8cc6475a473c069249523961fe92b091c7193490b48df808e4bd2469c64d25b923463289248919f0e8490048bb80e6457245cc07322e122de3c890ec91630e8488648af80d6022a453c65b255917c603285f0869318c41a448a587fa48923fbc0690fed071e0e3917c91471e1c8c648a18f16465a3d3c7a72311227e2d688d0833306140cc41ab830e06aa0d8c18703611e763c3879c83c7071c0f141e1838e07820cdc185033506760c2819c832b06140ca4197830a065a203c3f5080d10261fa8408881f0fd420741af830e06ba0d6c187035908160e4820483fb07240fe442b87ee10aa100c1c9040107fe0e481fe8f631e243d847b78f121eda3d9c7890f651ebe3c487ae91231e1c88547998f0e1e623cdc7870f351ed63c487b490db116c97b482b90da20aa40fc86d103d2196458886490d722c445747e790d61f9a3fcc86b0ff11f8e45387e29107229c441409991a60262420c8d31081202e469880a90af238c42b486391da218a3f0c8ed0fc1219e47b886690b323dc42c4861919e2182161c8cf0585122646f8488911b237c44647fd91ce1ff2279c8e509e51f5e47287d68bf322ec2fc488f917217e2443c8b70bf115e6452857890cf227c2bc4865914615e2431c8a10af113ce44784f290c322442794489910e12221bac86706e9214e43183748ff721941ba47e190c20dd2161c853058502663fd809880131f8400447df8fbe00223ebc7d700111f8e3f180088fcf1f9c004526d80c649b292ac06d251147de034925490ef114443b51cf839e47da314c78f239d077e31481dea38701a48e151838f16460a8cec2252339461e3c69186a2f701e48bd429980ea0a62090c18f02411d1e3c787468483074c12047bd8f1a1ef23e0c78d0f811f0e3c687c284230744108420f83a2083a0d3c18b034d07ce0e781f283e3073c0f841ed839e07b20f7c1cf03dd08360e8820c8d3f1e4434f47a58f161e923d1c78b0f451e863c587a0887b0ffc21e42d183aa0b420f5c1cf03d506f60c681bc8f531e2c3d448178746205a210c3fd0841453e03c914ea2ff174c8bf52b58cd24ad2929c07924a549ee03a927aa3270f4c8c940dd8f1a037210ac07d042945861fe9160a20716cc881530b80c601a47c8530987120e0c1a7530580da06cc982808aa60f13d42a55305801e056a981c80110dd4c0603692a4a447116c91152db8bd61b92419c33f1065080e32681c925b6080a970c06d25c109de03781d105260842138c27106f609da97fc57f09a14bf6038808aa5f71c2c33c52f9812e03ba97bc03b08194bd60cf92f3826e4bc600e80d2a5df11c4049523d808a11f20dac1b502b146e6020910980da022a17cc63b05f121ee21f8092906b072432583f723f622f4472883510f648f4101481d879e442214fc81d06ea22c4433421380de07448dc866705360a7c10952ed80de022a975c04501154ba6037925e907b21ac41e5275843e49d2109c21325cf0cbc1ca52e5891612da965c663259546d68da867aa5c7011423b91a0a5c3057c96fc00f0115488e01d922323354b7610f91c725b746d433e514f83a20d2c8a75229a45219ea96cc58d0aa94b5e0e8833d0cd6083a96ac5d525a7122c26552d183a2084c108832f0521497e0e8925e881b0fd4310840ca5830fdc96045078a2e141a003c649000d4b3e0e482810401488e45f83f50c42488a966c1c9040549d60e4864d24e949260e4926d05024922965c7b90ef523860828088918f192c2144007918e238400352c98bd619ea963c19f026d4afe0e892bea58b03e401352c38b4e179a960c52d085544d60e8834b22694afe19d9134a457192c915525f8cd6497a95ec6970b2d4aee12e8394a3cf1fe48f3867aa2ff1c148bf521180f6484295cc5030b2d4ade2628596a56b0ffc03d854908794ace2d68520a563013c210851709a54abe1e38350a55b1c7434544d38916165a267c4cf0b0e134a955c62b0e9d4aa60d4815a9003239440048cd91be2332953c1b302b54a96022808c90bf23dc42f8374897716b425d52a38cbe4982147c28f07294a863028688a53f17242f3529d8e761dea948d29124d94a6e2f48428a533074489a452780820232291c5230afa149a94ac09725294a160349284a48f491c8e352978082022a94ad29124894a4e214929181de4a3e402887ea51b18cc945c65d0d11499e2c685870a9521c643888e700d2499a944c03f01154a1e01f808c8be317c42f49275862e080a17cc3fd009649d2176c2f905da0e52942d245246e471e0e491c6a5071a4c3585281833e035293fc6350d1149f6294877ea423197c1ff846f242149ee14985eca4f3182430580268fef0fdc19187f724aa48de91b8882a4ef0ffc318804b08d649d62578420895b12b42548596a4c318d4930527383660572938c5cd0b2d491e923883ca4df0fd4206515987fe19742379158a4db1944214526b833e011c06a487780ba491239fc73f07290d26391868886870d0c1a483948fcb1f9443b48dd91ca2372934c65f08d64972933c87d23854996023819f013a095c06952638392016c8e3c657238d)) (q (ReplayFast.packedGroup 6 0xfac7ab4ffb812611ec21f90211f963f4e1f58fd29f973f2c01d8409092a127c0b082651ff540869b790209ec7221441e887f111a201443e87fd226e018403692552212003c014815f0aa60c4c10282812096041c7b1504b8aa6418c7b1cf631ec218cc820c71d11d540867a892491f953fc6049847907e24152074c09301c611cc23d80e924aa3fd49a3922e9fb3067c06980d504ca23462d68681891612c2074c09301c611cc23c904b08f6415c21f8f5b01d20fac7fa816f208103a601b8061039201b495440e3812610fc810868101c63e447ce8f9b1f3211dc9858f970c4221c46578f4724aa03a47bf88bd116a3fc23f3c3d3072903a68fd821f1f45038e3409021012610fc468924707ee018c9b881c9269a470c074887d110a041c89b883d0fce413c7af803f24aa4a247fc8015246a41a413280d3033e3f6401d81110fb6038c102831707d6411291ac49f0c4e101a3f3d3712386221441e934d246a49543f35235a6e2470c8d388bd10fa44dc083934d1eb2188433c84e1080d03a607483f120d5418e04b8037094203b406184ed0352064c821c5d9038903a621f924701d2470c442883d269a1f9e83183eb26bd03a68e18885107a21fc402887d269a072403183f700da49543f380e901da025c7ac904307d648d2923c43f20b2408c825864d208648be1f5904091a310fc23b902520ae4d341f588d081d344dc03081c90352056c0ae91ef021e0c4c10280e90fb648bc7ac803b1e9948be65780331fa9418e030904324ea3fca823c097263232ba821c621043e19f445f88bd226e4dcc657806d25124c42468d0252386469c45e806120ba4cb482188d10cfa491c830861f20ce2e2c8314681a042024c21f855708fa01143408f911f3a3e649a6930b22123dfc296842b110a20f47f8d2751f451a0604990210aae11f4022868122123fb67f6816f203e0fb4815468187d61a023f3c06d25123d7c04b80ed0352056c8f7810f1fb200cc3f3483b91ee4a7a340d0210126155c23e80450d024114045806d26d91a0604990210aae11f4022808b00da00549a6843f0d0241047f891c30a5a22048d3889d117a20ec0838f57245e411c55ec61d0e2219e241dc43f099e1584824871f08222b2426e8abc8d034d3421f821f10761a029b9c061116a469c93a91c31fe94086810937187e240aa810c09308da01c423890211f3a3e6c7cb93711f473e541f68fa2a6e3193410f919b117e44dc65792891e8d40861f59020a6df05a47a6536b90da4daa894c2ff0a39408681080610392024c2368071087e44a49b892891ebe4dcc9b78ff8a6e700dc954c3f5020e025c9545371843e4d7e1f89048a5bf219c40a5129a09e087c81f5021812611b40388471087e4a24810905d209a44a47ae502180e24a2403081c920424b7c9af8ff91ebe4dbe04b803709424dbc94b8fd8a6df0fd408887d726dd4d7e038864d2336488c45f9137195e4a5c7a652dfa52e4d7c7f9502180e24a2403081c920420fd496f8f5f020e025c01b92a989424aa49b7c86f08114aa640087d701da043c95452df8c9a18848cd9223040622fc189913722d64daa810c07125124b7c810815aa6db05bc7fc536b995e3d329b4c1751ef54b2623b904aa45310a438792289077017c93a883b1106470c9a34fff917a23b68d391c28d034b2421f8ff52386469c45e92dd1ffe0c4c0308ff90d021c244769000a45b192c214862124594d9e01d926ea6cb16a42585363892a127c06b826520bd4c467ad8f531eb2018c32591c311a2188496e91a71ec2234c18988bd1eca4bdc38488ed1ecd44a63269128a043057c0d48313209e40847ac80610c9a4b34083809726214c0e24591949faf03bc98184089fa73f5c7e9816920854d867fa8ff31ea2018c04b84a1263b4c74077535f9faa05a48265235a08a3d5c91a903ea6bb40d481792351ea94d6e0968120a497187c33e4caf806e492a5c5c73b25952e065c08b8b027e32ba5c0c14302822e029acd127080d48de966923708554d5e819852f20754d562ea83d103793f5e0b3816f1fad4b267fc8fed1ffa0184140870f040220e445a88cd117a4b2437247df8fbe03ba9a9c04526a318d4210534f8dee133a9a6c64d0cb241629a5c2c506114d2632e868ca68f05bc82b5345808a48629a1c03b0aa54d0618b92dc813f027c06a533f8e361a1a99ec06f011d4cee32e929ca2fb45f481647df900a1f7a99cc51f0b1a12ca91ac0372496192c91a533780de45c299ac88d10e51a0634085e90cfd4cce7a8852d1eb917be0e4831724ea087c10188370bde1f6a998c61f04054cbe31d92e4a65b410c82e821f20494cae393868ea65301c487653278bae06f2992c48f014d3ffe18b83191ffd4c8e96687e310754c860319317262a453c330821104f203cc4018805226e21fc21485e90caa414c7b2931f8942102a98ac0631ea6408498a809701da4c764018805226e21fc94dd29b08154c6e0838f54a6334c0c076531780c6470c43f880501da025c7aa53159ea612848105313a24e4bda988c839100a03b2987d2f70c4200ec45f930da26e49ba97bc6210cf54bd6332843ca5bb470c958d23723ed4ab63188686a49712848cf5247a04a491c832524980661284204518da31a470a912c63b0841485e01987daa42705d47ec52018e8e18628ebc5850b1a) (q (ReplayFast.packedGroup 6 0x4c4c65740e987a20d42071c50d2571001604980e3000a1ffc7cc806f01d23dfc2388f9b011601040b48f7a81d311c495f8f9500de03a47cd47ff800a038c0378093087e022c0148045007e3e5c7a384a11f2645c47cf86510ffe3e7423d8f9b081221bc8d38425042614ac7d08f7e8fff194438784278c42043c657421380ce4b02074d29726d10016071806f012610fc07484730cc211e4108827925120014083931b01163d6c7ac8de300521944936887d10fe44dc466840924de138496d400581c603a403792890cc2084413c809308f211cc23d843f1ece018c0028f610ffe084c7ae8097094200dc98e421380de1984108827925121ffc2138f511ae635d40b78f5707ca084a213c063012e00dc0779361100a14b443f84268fff018c3ff8803251e109a002cf6700c6038c074806f251219841088279012611e423d843f24a6453c7b09243000a3d7483280970caa4a4a002c0631fe23d348f781a9000a4c84402803710fe49147b24f4d9faa3d5c0ba8f4c9fab018c7ea4ff180c63d6494a905281e710040794f6781c603a4049847300de133c92190309ec3024c0748473099d1ffe826852d1fe503a607480e300de024c21f87ff1ec211dc7b34fdb84ba1a643724fd9878e0fca444c037094222227ebc5db10c622aa444c4ef1116222489b91a725353f5604b803709423f5a7b3c06325124d727b0c0e90846024c23e80e3008a4bb27afc70f206d1ffe074842301c601bc8b884ce880f0b14183428d8cd60842074c0e3012610fc146855708e203a47fd903100de45c4944905b1eb61c3c0838406851b0a34071806f2512024c21f808b008a11f4336929904224c6c3ff9034959323e43da48039fe63d6402f92f88fff0f3c13c902f1bba376c7aa8097195e128443788731002223407784ef00be1c3c7f7903d206e0d041f4829b07291a4611f86188a3316142c684d081e7146434840f18ab62b2a002c0f3000a03c2146c3eb01c601bc14681070ffe4a247ae47ff851a041c3ff80e3020e01bc9448f5102de3d5a3ffc0e300de4a5c049843f24aa378c7ad8f5f1e9a191c3878ac90bd721b4310810e851b038c14687ff00be17ac7fb90568bd71ffc02f800501c601bc94b9171012610fc4018ff91fea3ff42f58ac88fff038c04987ff01d23fec7ec90568fff413c82880e300de45c426780e300de45c4049843f15924a24976804126d621bc43988010ffe22347b38f610bd7191c310870f0cf222fc89b886d07e23f6a146c0e300de45c4049843f1faa0a34002805f1006133c7fc8ffd0cda2b24387821104f217ac27784a125123d42401c0e300de024c92a9109001e0114020815f02b611f40d4866d042209e40788803226e40fa7eac06f087e03a47fd90571faa19b410882791fe2419a146d04f01c601bc8b884cf051a41469b69044851b038c976804100de4a2433682112532024c2369171087e1924564828d0c4221bc439913710021ffc44688bf1ece19e43878f60a09f038c03780932212011423e866d0422413c0748fd91ff5413e0379109001e056c0d4827901e6200c89b815f0082011492a903f851a484c822428da6d60a32812c33b02b9408e2c5859509993f56819917120c1379630286d09bc701bc8b892891ec12b26071806f0cda024c236902f25320844146810725123d62146c06f22e24144387828d1bc637947ea8ac907ce0d0a465c5d5037917ae3238889111a232c46085ea95933fcc829852f056a2b227ead03f221201040ba8fd4a0431a74372c09d048117ae37285eb0cf13fee7fd905908f6415a7fdc47108e641727ecc06f087e11c48199171251241847ec8f5c9fef419489a8ff69fe31c3c32386210cf222f446586e50d26417c3928ad49fb31c3c203ccaf09423e42087d1270cf1038e0718f9301c640740498ff108f211ec21f8fd9238621f489b80e3021e40cc8178fef1ff64c6c0b4816f007e4a247e8902d002a005c0cf9281026e125417f90390c56101a7fdcfd901c6024c21f810f1fde3fc423d90330a5a2b2a7f8c0e3012610fc7ec9035021e3fbc21f91c300c6221441e92751fa640b2087d1c310fa072403183f700da495498d93171eaa06a404b91ef02b63f4408792169fb3038c7ec901c9fdb156c6874fd98126038c818847108e601c42369289206640d48178f550c9a40d46579137117e466c8be8fd387de40f27e5c65b0c621c543444fa3893e467a7c8d33509dd03a60748471259103a682b846d2099038e049843f01c611ec239847901d23e447cd8f991f2e3f2c7bf816f1f453f2e92a91091e8e00a47b1c4a110e210227a9d1c3236613b2074c09301c611e4239847b087e03a481190251fda01b492a91091ea6003c014810702b606a498a40e98126038c23d843f00c203a48e1887d10fe44dc3fe8805111a3fc47b18f671eba00fc9449255002a3fdc9b18fd3033e034c13284070c4e417a7b3c10720c53d8e049843f08f63fc48e18881113a21fc446880510fa1ff489b865900c211e47b18ffb020e3f2c020808b002a3f64999856109d2413c7b34fcb80c2024c21f91c310fa44dc3fe887f100a2234440889d1fe219647b18ffb020e40847e5852d02d215842748fdb209f1c9c6874ffb812610fc8318ffb0082022c00a904f033e0354069849504ca101c31383f120dd413e7a8816f2097) (ReplayFast.packedGroup 6 0x18bc20591a3092a090c8ed52c1a3c620b295cc3a9034d3e8613b8f3f08c611647d090d8a56f12fc95b52a9833e47d294dc637252b0bec0f8528f85be4a3a949c62f08153e6e329802b020a3e6a947c62d03c14676317931e81df467486382771e7e03bc7bb80c124eb042c25084bb14e146768ce80ef1eee030487182771e7e042c537846b21a249b6328802b02164722911c48d0d3d415632f868a9ec70b141a84f618c563d82077c2771e7e0fac85980ef210e49ec7e28109233a488c13b8f3f24f63f1402b80c121c64154863803101121fcc8d3926d21a211bc7b1505584ee3cfc28881711fd503be85980c121c609dc79f805b0ca649d47e281090502080441c880501de000c832845908c605c4863905521b149d6871865304ee3cfc85980c10136467493a928f21a211bc911529183664062947d0e30ca609dc79f805b018210a49a08885203220f40d9807304024a0613c8102a4eb026c13b8f3f00b642cc93a81b3250201cc08190d104f24632940c2771e7e4844911527583ea42cc80c8353179f0c5c5e752718cbe11ac90e524984ee3cfc014802f03de41b2909c635218d4196329805b02123e6e1408089237608027b1d32b21cd030687182771e7e030490990e1233a3d8c7bb804920c93d8e84e921321c200a400582771e7e3e6c843821920da014402690c71fd648bc7b190d0a48f05cc86c523b910610a291ac65f08de1a32917c2771e7e05940b99019242243627cdc2771e7e49ec2f68fc504f2015c04b81052522434413b8f3f245e40640b58f9aa45f09dc79f9253242242cc911c17721b1484e00582771e7e08841148227210e42cc84e906d00a2013402490c71fd63ddc22f921321a2017491190190676083413c82931f8a025c0829290a44709dc0b28f3ea42709dc79f82292166088484392bf20bf059480c40c1a1c6417c7bb92130181467613b8f3f233a485e22690d0a42709dc0438f3ea33b09dc79f926908b2431a060c2771e7e0304870906507b709dc79f8eb11d5e18dc0f881ef075a0a4480c919d210e0874859909d04aa0f6a8cec0791ef50f6e7588eaf07b50a4613b8f3f02d6059485982fb1fd5030613b8f3f010600ac7588eaf044208a41139087216642748368291002e01f403c807521a240647e28165012e49b47f5887d05f61ff40f581370486064c060429184be4b442fd81f103de0bac12a8291072a0cd4106425f84be0bdc0f5513588d61082893c66d042141be0f881ef05ee09541ca505f84ee3cfc82f9065a0da088c831cf9b2139418613b844d1e7d417e13b8f3f20c642cc82f908704424182831c2771e7e08a4830d09d21c20984826505f9d623abc84e8ff39fe609840f792050bf617f417592d1052200541078241066a0e5282ec1651fd53fce17b8ff2a0b71254214923b0815416620591270cf523b64769086a0af00ec16e81e0a0ab14447f550538c8207c2828c51106193e5e7cb88bea09f0eb4889504d8c6e07ba81fc4f524e13ffe2d692e49ffb00f4317926f05ba3fee43c87e903c109de13b909c9ff30b748594ff78a3643927facfff0cf53fce13381ea9f23196c99f4f7f808609c27bdc6610c6e17be927821103e220740f745eb8c8607c213bc87b0bde421c13b93370bd6133a46dc64303dd17ae2f79087266e438c0378f7f1fd6236c7bb803f011e11b42388473218e436487086470e1e17aa46dc5ef210e4cdc8718f7f1fd609dc7e28107012611b42388473218e4364870886d09421c3c7c845ef90f63dfc7f585ef21c2236c0368f7b218e00ec049847321a2470c43e913724de102430d862f094241b47bb80431fe309840f748dba0323dfc7f58ff102d243622f7cff121b23dfc7f585ef043641b4021910902d240622f7c64d1fe2436443d82771f8a01847bf8feb11b641b40218ff32166488c863864303de09847bb80970066442480c81110bdd3fce7bf8feb10f63fc446d906d0086193486c8eb11d5e488c863864303de07c412f825507b70bac1ed839491b7188c46d919d1f35236e32688da9fe321ec7bf8feb012611dc238847b218e4344870803b0c423d827eac04303d53e7e2e691469eff3e7c86880711efe436423885269f3f010497690871f3e024a7d0c511218d3e7e7bf90d908f6438413b8fc500c6192c21f8429110a20f494b806d203249d47cdd0b307da439a7bfc0411efe442480c4f998b9a152a7cbd15b03c13dfe1f5816f21653d66239808e84ef01ac13b92eb218d09de035808b04ee421c049843f1eb200a4021906d0c5e086c7bf90e09ec321c493742779ec242cc049843f00d649ec13b829321c21914336820d1eb6434419d8f772032019c214887d226e32ba7b0cf591ec241b47b2c06b1bc53d86112821721c249ec8434f5980d63d847ac90c7008a11dc0474f599ec222bc049847b1eb243827b0c06b1eca3fac7b090e124f6421c7bd90c7007622bc021906d0c5e024c21f8f7f88e649bc43890d09ef7011423c808e9ec33d8486c8f651fd6488c8638f6780d64baa7b2c06b252d3d86322864d04ee421a7aec5b50d013d6e03592889eb3010c020803f20da3fac7bb8caf10f21fa4873909d233a3d461f690b29e9b12845384f47807a49ba6f1c043011535d63268221040135ce363872c919b450c245857b0995200e150915c8fff009c0a581028a1b)))) (q (q (ReplayFast.packedGroup 6 0x417c012801d023e1d1c30c869d072a0a8c0dd810281df09dc79f840d01de3faa206c4a921c2030414880c307b6421c026929b081a045c32c82771e7e016c12f80c303664a9c8a48529062648da28bc0c101860f6c47644a9852209dc79f80c101860f6c843805b04be4c6c859840d02e23fac87381b3229243941899330852309dc79f80c300ee01cc868829121c2114c98d840d8182030c1ed90872032097c9a090b28523030c0399019001618dc14881f084bf030c06082771e7e0f6c843821904be41b21edc0751005097e06082771e7e088492490e0818709dc79f825f210e103406182190952013483640c3a63642cc2f8851704ee3cfc7e2805707b6431c01888e101121fd43fe840d0326067c7bb80970942030a2f8c51704ee3cfc7e2805707b6431c01888e101121fd489b840d0be2013496845f18a2e09dc79f8fc500ae0f6c863803111c202243fa9137081a17c47a3906d24de0c1431590e48be3145c13b8f3f1f8a015c1ed90c70062238404487f3116a1fd489b840d04be421c36d90190be249ba470cfc504ee042479f451787b6431c13b84591e7d0f6e206804f09520f6c28890d884ff188c017864d00ae1fd43f9915b116a071c0f08d75259a0af41cc827b04fe130e42f884304a112a6206825f210e09dc79f8219043a088483690b3253643821edc40d1f8a09dc79f81091f4212a41ed8f77081a013c13b8f3f1f8a015c044816d02ee00bc80c90b325b641b2254c2771e7e0d5446284a921c2119c28b44a98fe6469c1ed8f77081a013c12f908701823ac475786351f42470c86891350952130c28343db881a097c8438fc504ee3cfc1ed90e10442193428d90e50c3e3fdc86c846711c13fde288840c8a2f097c843864d04ee3cfc110840d1fee19f21edcfc504ee3cfc082802b081a013c12f90870a22436428b90d10cb211448e4821907b641b228bc635081a013c89a848b081a18d40278517226a02a425b5063809207ba206cfeb04ee3cfc92382771e7e3f14084840c8a7b21c4205440d84ee3cfc0b28fc520c6438413b8f3f005a015c12f9087044214f4044864d249a434406087f5226e406403d854125ea11a42065063a13a09dc79f922f21a2097c843930d20da08640168fc500ae418498c80c10e3a48ec060871d0fea44dc13b8f3f005a418c30d863523cd4c3606092498c6e410484e5243809a4a6a91dc43f0d1d3d1e3178f468bdf190c02885eea427084440e924e84bf097c84e51e7a4de431a873c04d0c820c140f850e381124c343fa506f8e36439a7f9c62323cd17f6120839484bf030433382771e7e3ac475782951fe608441078015001617f438e90e10452089c859906d066a0cbc12f839504aa3d4634e82408bfb030414a8667041e09dc79f906f0bfa1c1c2e983d30f82438c870863720da088c7a850e384ee3cfc1148f50a0df030414a86670422002c10782771e7e3ac4757906321c208a411390b320da0cd4197906ea0c723ac0604ff381820a543338fc520c64384921871d00fa083c86890e31fe61fd48ad88eb01821c7413b8f3f0c3617f431b86330e0e41b487285d307a600bc0f082df1ea21f02871c2771e7e10fc22392130d15418e7e282771e7e418c2328ff384ee3cfc02b867f1eee3fcc836802f26313fce06082950cce09dc79f8eb11d5e01241088ff300f242cc0b59018a0c709dc79f8fc500ae09dc79f87f3234e030414a8667042201f48688453118d2386989867f8056015c470440d881a431a077c1712165030633f90632032492491d8f7721c603bc8708647018209dc79f932100aa016c02b805d210e3f14868870f0a1a431c99690d903664caa996c54108d2442a995c2771e7e05cc0bb8feb21660cec8a45321a49209dc79f923b1eee00ac060931d82160222831c2771e7e05ac831531b87d6427233fd24921c603bc870864701820d54462870f0cfd4c5e17e81f0a62300ac323810b0e1e479e8f38088a49303bc870853d84ee119479f453b8a7a14ec2cb523b81de438413b8f3f08ca03bc870931120da188c87186470182492491d931386aa231433e524984ee3cfc02a805900b6015c80c90871f8a06cc8ee8293213948ee92480c104ee3cfc04480ef21c24c448368623249248ec86890e30c8e030413b8f3f0e1e042433d8fc5117e22f403b915b116a071c0f0824305a6237c7f5816502e24a4480c90b323ba4afc9894ffb808e067c36d82d31ff649ba988d249018209dc79f93171f8a015c988931982120222988d31121394a4613b8f3f02ca4a4298bc049247643441ff81cf00ee026c01393171fd609dc79f8eb11d5e427413091db23ea16d495b811f20bd3fde30f8ff6a62f42747588eaf04c2499446f830105e20f841ca531180920d544629310a6170a046ba524984ee3cfc014802f006200b483690c71fd6190c985931704c2492298bd0e301de438438780c10e5a29da98ac17721654c2e13b8f3f02124c2c7e252db833e045c17d8136a4774b6c0258049008e431c8368feb21c603bc87082771e7e0174323923b01de4384873909d0c42030441890571ea14c4e13c8d75210d4c4687180ef21c2191c060826103de186c33e530b833e47d4130909ca5b709dc79f805d21c603bc87080c12452186c311906d1fe24272914c64724514b46836862f24dd03be077909ca593) (ReplayFast.packedGroup 6 0x7446fb80690cb2073c6ed818f031a22d48d38213248a10ac6e18e390a52058c19f83131c2e085c8fb5279831e064493c53b380a64ecc4d1c63113461a229dac63111121c2434453b38b2a162c9d8c65b0cbe132a9d7c6050db14ea60b98da6a74f160c2c893aea74310fc237926d1c4130560c7818d02b5268e3908e3e83bf11d434640539346014c70e81df00a2013c6bc8e2d1bb609246d3837d071e09cc2ca8583071612dc251850f1c6a0c3c1718c14985305946e141df809e369c0228c291a81014e6bc8e2d13460df41c7827300a609240ef8dda985305cc71241df809a10142c1859103be07b4207c6410a49077e0268da7008635040c6816502e2370c70b8363241d014e2c18595080a12e46bc8e2d094a268c1be838f04e6014c021804d1a82369c0ef81711c2d077e0ef8da705fa4ea460a41df880a4e9a029c5830b2a101425c8d791c5a129431389a300520df41c782731bb64e846a0805303be35046ed84a51c2e088c5db41df894a06345b48627081e21e43f481df010e08646108df72652370c0a0816d1852159471253a19bb6062c58280290082369c09381e3274220c29d7c0410a3d4eb62c185910a3d4eae22684631cf14ea60c5812716094e9e2c185910a494e9619d920ea74716741b4c5bf06d14e868af840ea73f0ffc26a539d8322063408149a386fa0e3c13985950b0638b46bc939d096e376c12484a313454e766bc8e2d06fa0e3c1398595031e062c2c18191039e45a401384b91c3a12944d28947017224628f1c43f23c54e6e8dd80889347063c0c889a3134a009a9ccc141035922862d783b111414e5e17e81eca72b02fc0cd53938d6a1afc30c539188060ffc2a6538f8c7618e428e534f885a04049a7538d8f221a6e34d8596a717167c7fb5389829a054c01353878b7a1e240c2859f10c54e1627a85650a3d4dce1829372a70708f4155538187fa1004258537f8b3e4dd29bec59f26ea44cc2ed537b8d0610cc23e5379819a069a410c58d0b0e153a1b4c1b104a720842ed424f84a60da4127537791ea43e41e2935f03621b7406f84d4a5b3173496c84d4a41313d42e6842d0aca481c2a68761027248229bac39f0172066a29dc53b099949261db87a4a05316dc9244efb9df641a41109028a6e719040f942ad8e0a0aa6156838305514dc636184b08deb1bd41eb87c2a66b16ac99a536f90960a0a9b6c66b041d048627e8120a6d70eac89c536980ea08329b1d299099d4d8695a910b069d4d7e1e285c50f694d762e79186a69b124c05353478152092a99fc63d03dd417e091905ea66b1f4489c52318c0e48c2999c5a10f354cc611a84c2a657081c1b25329867601e48a4515581be4552990c85f1086093298dd30d05114c662e99186a62b01e410653138c7a07b2677c7890f0e33ba986c82910a14b6e0fb8282a48f1aa41d088910172491a0cec84921e60672968c84b05114a6e0f692918c8218f43d45275846a0942926c6af0b421e72924c3b72271228e2d088a2a477211442a923aa48f47fc129523b84a20dcc17452378d421ea2917c20723e5225636086b70c3114de44a8536a42f1b7c3da51e7858a0c2a8d8c76102720d4a87fc5210b1a12da872c63f0841438610782150dfe133a86cc667041d434647a87b4a18f13e409050b3843241da84ec26d210f18f40f8506f87461694350879aa0db13d42a65061886e186282fc74906150c9e0fb8326a0bb01d40135019878a1ecc7fcd0f703613fde09381989feb0c3c7f5c38904dd3f161e482aa9f4314042cb4f778ed21eca7b0c2bd10bd3ac67588178912b225447f4f3f8c8207b2758c80d102123b6136823b0da1239631c875f0c1a1b42470c04d03d520b609c876106a1200e3578f788ffb18dc0f647fb83da07ac2fd800b042117c640588268a7b18dc206c04303dd0a46239932884ef18cc28b425f8c6a2392077c07321fd030e311802f0fea1fcc8ad88b5038e07846ba8399046a193402d8d7504be4b32060c0c30182131c077425f857a0eec0ddc289109e1fea077c2771e7e03bc836802f04be434414881bb081a20b48d181e104860b4c0858f77213a237c7f583eb1ff1103620690d0837706ec8684291852209dc79f80ef20da18bc31190c721c211d486c909d07d64c520ddc0ef20da030406183db210e19640dd82771e7e00bc02d825f2361145e32d871b0d110a46060829121c241bc14890e10182196c06183db210e19640dd82771e7e03bc836802f04be1a2c5ef861b0c6a431c8e484a989c214f2148c0ef20da188c13b8f3f005e097c06180c10522103441691a30486427414b82b8881b06ec28b429181de41b431180c101860f6c84386590376097c3848ff48377030c06084c720c24342077c0c3018209dc79f80ef098e485a077c0c1018603bc26390d0823f18dc34440ef8522030406183db210e09dc79f8eb11d5e12a48708637081a3fac01680ef023e17c480c87fd05d60bf417b90e5100607bc4708553218e0ff48e6839503760cdc0ac48e184ee3cfc32c805b04be030c43788b5234e47dc21583130a524a440b1480384ee3cfc01680511ec2431a3fec4a921c218dc0f8805100923ddc863825f04ee49d479f45f184ee3cfc206905c823f03bc13b8f3f081a3fac25490e10c6e030432d80c30522073c7588eaf001e07c417582fd05ee)) (q (ReplayFast.packedGroup 6 0x3ac6cd80a90a1a382493d8075000d14366f6850d1cce22dc1c780a906fa09d40a28d59043217ca45bc63507fa05146ac85950b0602a425b858b0716164421f844d08c63fcc2108e7f1d2222dc00580110cbe456428792008be705146ac805b0056042c2ca8583015212dc0c580890fe6469c937846b238639fa286c1451ab200ac08580eb1b3611648ce8e2d10f249ec3fc8e0900b60864044414581d6366c2ca8583015212dc2c5806b278a014c14b82931d52382426583ff028a399c2f98ded0a1a3a741888f59028a4e9a33fcbb724891436329870f08ae086c28645f3831e06448d740eb8b2a02a40758d590b16037c266807100a60fc4759414580e20114940846d0c061082075c0df0b2a02a42c580eb028a001c03e84cc828b03ac06f85950b16051426841fd80f20cec106414581be16542c5829521de1332075c02b00ae041c04b85950b0602a425b8e09039207f46e780eb043a4f1c10c8e4d1c5a37b492186371b6a051408887df07ee0fd473f8eaf1ccd03ae7048057020e025c05485f31d523fcc33f91bb01d53fce2ca8583096e113423284591cfe3a747338635226a002c02985e98e3a4a8a075c097020e015c70485f31d5207f46e7802b0cfe1fd43f99137234e03ac8e18e7f1c5a3fcc90585e91d393fce13c802b0b2a160c05484b706260c5c1918e4d018217a474e8caf1cce3abc6f68ff30e1248cc7594eaf8b0616448b080510c8611a43ebd31703e20bec29045e98cca1c7493086891cce186c98f41fd9c1200ac02b81fd100219fc3fa87f3226e469c8e18e7f0bd222d496683130fad17a62f4864d0cae3a7475792b508d64c7c7334801889a11942318e7f1d3a484474847d78fe6469c0c7818d238639fc03d81588be70a04329919683fb382406f85950b164f1c10c8e2d1bda18dc82084d0828b0a048208ea881d7072440088b5040207f407585f3028a1f5a7f9c21908ca19347f94bb7976e02e457a53c98b8a06c29e3ce0904423a729e2c191031a01ac08153c38c3a088433d53c18b2a162c87784caa77f16542c58093277b11c426551278b4a0e8c3cd4dd182921da46e850ef80fa449a6b5d0ef149534c66988107021234b2698cd31021635aa9ddcdf7044238a29dbc07109994ece2ca858b09a14e9662d8a78a6e71134936532d831606340e24da582d2369262dc0071af24cb40838d90970b37dc6e183850716063470b834d062e2e140738c5aa65b01ac0858d409ae304fc05c8d70a6470ffc26552ef8e421a22940c18f03220ff40228026a4df2acc52280bf1509491651d8a71017e29a28d7c1cf0086009a343c6310e2a1a1a894c5950b1640667e584ca9a93198434445539cd639442a993971d6d30a62e29018933f44041004989809a4dca4b2c05d235e21da343c65b0d0d250623284571a9124060938c4e8a67183436c42138b2a162c26541ff809e1b6a058c05d0855016634a91bc800f01640038e17248a4ecc7148059000e385c6bc838f06fa11840ff81cf03a209b46ed8df7006a188c112864d0162262433e8985117e22f405f91370426102c710846d1c3907fe9d98e2900b2001c70b846103fe155c0c78191004e0ff41ff847d276638a402c80071c2e118404681ff808a010c0208e1d1bb6369c1128ffc8163062c0e789390436376a033c3fd07fe120a003c059276638a40c7818d0162056c0ac831306760cfc6fb8e39000e4bbc937912b040621b402d88bf1a8244dc03340078b22155c2c5854b07fe38e43268529031e06440c68461004e073c6ed86230436080c0038061107a364494081fe816301640c781911b8614cc48083fd0162009c0e88df69203155c6148835831e062c2c18591225204da058cdc300ca4ecc714864d00b214cc2308d79071e063c1be819107fa45a4013826d1bb600d4311821b016205b46a0846d106a3882058c0650392062c0c689011282267c4b280b1027604fc99145338a660162977c46708b635040228e1ca4df086c1108ddb00863502299cdc30a660104614c1691b4d14ce2998dc290db192433e453382da3502033c045008238744368da680b34ecc7148d79031a4edc02c926f1c42192c6148d41008a010c70e8ddb088a089410d8e171bee4ba465793a51c7221bc6e191a700ce14cc2154c29844e08a41108ddb1c2e37dc0268da7031a4e94614526f80b24edc9d98e2925de3504113926f1bb601346d352efa5de3892937c2290442385c6fb92bf185101669d98e29276e016493784651a8149be02284571c390d2e0c7818d0a82056a02cd3b31c524edc89580291af216540c5858300b2011402180411c3a376c6d384b3195e128443c87e903c2049c57a4059a76638a49db912b005238946bc8d4100b20d2c98e512b8c42188c70e80511bb50d2e3fa915b226e00a49378e1d00a24ef46ed416383ca09b202cc18f031a017402d80591c4237dc6e1932d0a82058c1a58e1d1c721284324912aa76f4edc71253b98452089c70b92951bb547c60c781910c2647c29dbd3b31c52014c1c7818f06fa06449db8027039e0744301861104da376c6fb864d04364eec9dc53bd83c214442878da705c638d29ddc1cf1bb60df41c585110a1e369c1878e3505c627029dccd790b2a160c70e84b308ae143438486d4a76f35e42ca858307fa387425984a113f149160bb8d408427) (q (ReplayFast.packedGroup 6 0x5bc02a80c327761d1c2a9800700fa015406187470aa6001c9dd807508691d1e71482271bb510d606185950b1610d426a40c38186350221ac0552776199c1a4917b00aa370c71482271bb618f42a9800700164ee40b28da6869338a41148e1680ab1d1c32e86310d1201541be83850fb501563a3865d0fca18c41a48553000e002c0f8805518b6162c1c285911f964a2c9a4876b0e1210fc3e183630efe10d42a681df1af238844448e1c8fcb0d242a98fcb000e01ec2ca858b00e613523a3c5950b164ec41a48553000e002c826863103e2006c0e7838b0b221f9417e87470c321adc34447e5870a18c41be86890fb71c841f9455380921f6a1a4c0c30aa60d223b5c63125dd154e33089a2869337dc6ed82191a8105be029882f0aa6162c1a4865f02de1b742ca84ca8aa71c8c318928a82df3f2c0b7876b0c621fd47068d591d2a3ae410e818304c62edc728802903da39ac9cb82d308ba3adc2a987370fc91dae39186311a92030c3b58d371a7a1fd46a887230c62162c1c2838b0b224a2c2a783571ac614be191852f19811dae0618d3d170a1dac6cd88dd809a060a3b5c7f50e4618c40c7858b0b2206349458d850ed620d4005815b0a96197c344476b8626030c318928b1ac6195c9218d3b1aa2063c0c5804f1a6a04dc6af82d30c5a1cdc3a788d511ba1dac951852b1a9936162c58591031a45240ae807b0a952e163fa85830b222e142908d358b2a162c9389018976f01440c14b858fea4eb2417c05307d6030c4178bb7170a36125dbcd45176e3552417c0c30fea060c026882f1a8a34d40ba8d50905f20bc74681771c9120be1148dab02e6391a3fac0c30b2a160c1f58da10c7a060c131804900a212cc4178d290be61fd2417c723254220ba694cd291aaa34f410f8d448feb16546d081830016162c3fa4da187d6030c2ca858b1b3617cc6d28d45176e36846aa4da581860fac6cd85f30b2a162c6d28da11b09369606183eb1b3617cc2ca858b170a3686555846f0999366e6cd8d3b1a7a085c6a24d599c1a08646f747e58fca4aaa694cd291ab1366e6cd8223043a375a6cdcdfb0432377a6c2ce49044e377a5c2c2291709356672482211bf534a6114821d1c092ede11282291a752e166aa82231bd12aae391866125591f6e31e826b03dd030e061806d031e062c2c58583031a4954003815b012607141f885670bcd030e3ed80c300822edc04984732251229e1f885e6818734a418880c308f24eb2061c7db0186366c31885950b164cf4047806b00e22aac4538df6955735642c585910a9a1f6c1c58385069a0e3c18b8d85054a38947108d910a5a2e145554d858c6216542c588a7914e13526accdc1042e370c4cf8dbe81871f6c6ac8d850186366e6e38dab02d2391a6c2c00b007e001c0b7c6610691030e02180c31bce05bc6df40c3842e030c6e04d59801600fc003872308f61a3a694c7db1a52010c6ac8d851c9237a410b8e049b0b3614112821f1bad36166ef821b1bf53566005803f000e4cdc6ac8d851b8e36ac0b493bf1c8d3616005803f000e4cdc02182251b424efc0ba8de69ab3372c6d881671c9134a63ed8bb7976e3924714899f1bd2085c9768e04976f1f6c6948bb71bee087c70b4bb780de2eda694c7db133e34a4112821b25da37ea694cddf043e4bb46eb4bb7a512001a4cfc0430305264e239847b0a9520be39186310da92006391863120a91f6e3ed803f00160fac00347db811617a62ca858b04fd14362ca858b000e09fe03593b68307098c99f40c39b4a380a059c38f06fa062c0c880d501b2012413740538b2a162c28684cd0fb6014c6c2804b016611b490c40b380a636143ed804b07fa14346cd80b31bda34a40c18d59005e042402b8e2d105e200445b8e0901860224832827f1d5217a474e48b7831e06440e8807d004d20be2869022900314340598ded0b2a162c10c8e2d1c1201f43fa47db8b0616542588e670a1a366c0598ded00a636141c7837d0b1605148e8824304de002c01f8d590212116402b87db043238243fad17109a11f6e317803d105e468a286c0b31bda014c6c285950b0606440c68e2d028a090c3ed80770a1a040c73384b104f20a5c149803d0c5e47447548e09007e194c6ac821900b6267c8d147db9c5a02cc6f687db00d6356403a8e09043239fc71687db00d6356422680731b9e4d041f58e4c8fb716542c58191031a040c14b84ca8a1b014c6c2804b07fa38b40a280b31bda063c0c8818d00ee040c0139279052e0a4c1598ea91c12498474e821b0e1e264a0a3c26f028b16540c5858303220364069804b096103ae06f84cc8167014c6c280b304c238b2061cd5908b2118c4008e671d22373c28881651b6902ce02485950316160c0c880db11b612c2029c0a901d6366c06180b300a63822061c0c3028a35642ca8583015212dc21f845922c2399a059c1451ab202cc10e8e4d07d638b2059c0c3028a356408580eb1b3616542c180a9096e063c0c880b322d23d3473340b38056016c04487f3234e22d43fa81c90b2a160c05484b70316063403b80731cfe373c1fb865923ee10ac0a4814716ba2b8405987da818705146ac802b021603ac69481831bda143474e8465044e188c45b8e0900b64c440618088916f03ac6cd80a900a706440c6807500a60a4c08145f3852601d48b893c08a1b) (ReplayFast.packedGroup 6 0x36c62d88db08a1b112c2864e098c9a4f0a702c44b2451380e222922c9bf70f0c90b4d85891636123f2c6470fc918b630f886c8bd318b42f44df78b864e620efc63503bd37be1cd8ff69bdb01cc953486180b64c2a01ac035233913ce1fd84f283130fec430409983120262161c1cd058512261fc84889b6b0e7c6da4da78b8a369a6d0c3bf1b4137a62e491469abf17246af4a73874629ca6f3c5a925c9377e01e92928e8f198c3a34dd788ba495a6e7c3a1249936462ea8d90895718f425548db80a2236a6e5c3ab2669370e2db92489b8301f48854dbf80a2473a6dac5a3272936c62a9863d03e236ae09881a69b4f0f143d94da58746169440690fb0332417c40b4da18b823dda41cc5a3107136461ea81010379361699784b29af30b1c60a4d758b76167c2ed4d6382aa4d526afc5a90bcd35668c281ae8aef23d43da87b10aee0c7c42f4d498b8605040d74d3d8bb646043d94d3b8bae0f643e04d358de6037260ac2a70556026c82e4b85875a3fac1844a738b4a066a4e4c6c704e5268e2458835096d259609f81aa91cf066c46ec81f11e61e6a45bc5630bcd20d641a84d0907b1b3c8c148398176066a41ad1dd00ee132a417c3d9264d0c5618a82828957012413581f2894f129c2558596865b18e402c432b865a0db419547f780b635d23fad1371e8d1f9630e92fa85230a442e6847326a616b427a84d28cab16b4245903e8bdf01bc33585ee8c57063c0c887e48bd30b8c0f0450d80d248a20f6c05300ae098c31e837d0716237418581ec869701ec1a54201a36a08020b7cd6707e2015e02b816f1a81071e0e38e7908aa396a0e3c4410892397a0b7c50d00a617a421f816f038e001a0b7c5e9087e14340b7805500a6162c2c8807100da15343158c5b038f474425781c68c5706345288a730282370a0e3c053038e18aa2f4c50d0bd202320b7c65502de01c423887f482df19540b785950b161f6c3fad287000d05be32a847702de1436005803f000d05be3fa8053031606440b7850c8feb143421f862a8fb701ac266468780d2268a315cddb1c3a00f4315465580ae3502191c5652595071e0c5819102df09ac06940db8036471202bc05700aa014c0b78e21089a036c1918e31038e001c3438838838f014c0e380db0fea05bc710844d05f23874315c05500a6062c0c880d501a61254121826b1bb618bc3fb432380a6036c0e387f502de3884226805d00aa062c0c8865124da47242148d79021221f417c80d31b2244dc8ad8e1d04d64b246ed40db8056036c6bc41c78fea05bc710844d00ae01540e384751c3a00c4191865d107249e2191c83500ae071c23a8e1d006205bc710844d0b2a162c32a87db0996006400d80530c6201541be85830d2a1c5419186190fba1cec36886d31c6a1254121826b0c56376c3fbc40b2262468a3edc057038e195441a84751c3a00c43fa816f1c42113402e80550b2a162c8f887f701121fcc45a91a711ce37dc266805502de388422687f7105e38c432887da905f06440c6882e8fef388402e85950b1606340848d9123ba132c13c82a1134637da32ac16f0b2a162c265805502de388402e844d038e015c23a8e1d006220e43fb8e390caa20d48e4818d0212364415091dc8fef38e432a818f031a37dc3fb8dc3182a14a42158159110a0c4c41e91f6907338e441c81091b2201d40398df70fee370a41cd2511c7120d602b81c708ea3874029816f1c42113402e805518b635e49d08e310cb64ed20e3c05302de3884226805700fe0154712847f038e001c62d8d79005649b44b28e311c721a1e32d8e3f064716542c5874701fe13320e3c0530fea071a0b7c835087e0c8c03b8d9107fe1fd445b8df700b6015c02a80530d0e38c40b78281107220144e48c5b25f235e24e4d27708b2387241ac32300ee36441ff87f5116e37dc02d805700aa014c41a8e2508de1a1c7188f9b1af2036c8324835864601ec4e4432387fe1fd445b805700aa014c0c78191000e009c06d92771c3a11641918e25106a27260b68dc2906b38740e78ddb0c5e001c41a8e171ffa3fec6d348359c4a20d49d443239bee0e141c59159242211bc71c83571b860c8c4e447f58fea084c0298fcb00ad268e32c918c91131b4406786d28feb014c02b87f5111125063179056911316442c1800b000e012c023851e8feb18c491a4435824e065202bc07f00a610d402b843f05f2250402b843500a610fc17c84591cc5015e02b8e288fcb073c0248026838f12bc8e84057886a1f9444489a300961fd402a8e1d2256071c6c8805721c5071e02a80530316071a3fac05500a6062c0848e1d1b22071e2638e310c8e1c3c97b88bf226e456c3fa81c701b1268e21a88891346014c0c5819101a6071c89887f49347474421a4889886a036c02947e58fca10d2417c2a102051f963f28e208feb1254257919f1c39071e02a8053048609ac0e38dda81b7062c0c880da8fcb0174029818b0322036c02a8053031606443f280d501a61254257824304d638748cf8ddb10f21fa40e347e58c9601540c580491bb61f940258e1d2256192c82d47e581b2090c96081c681b700a406d47db9c42074403a91c9031e06440148031004e0ff470e40db806200bc70e8ddb095e09ac06d47478d2a1ee438b8706886b01549d2416f8ca608041408d908187225c3cd405580a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc88a839504aa0c1c184875d01e61862a20c3ad28820e5412a8309286e4cec10f821d1e7951066b4821d1c2550eea1d8c789d630e8c7589104a87f0bc41ca543d90b22052a15c083285550ee5fe8cc503ee0fc4a1cc35f20fd4f7e1d6806d27be022aa1bd07f1e0e088c8155435a1e629caa19c3510cd6084403a88caa8630eb497693df83ca4f7aa17c20d26d201e4465542d875a07940978306a85707dc1af8f00a8531b743e1540d81965032a13c66324621df2195c85d0655509601f826ca8470eb4789806f02c7058c04547b7869e1d843db532f81ce415c36f932f104d508640e92c90322015c62d80270d42033c059541f9c2e3eac14c8394a83b162c1ca541b80e6466287bc237054a448c06f86dd21ee4f22a0cc661054d505e0f38b84a82b43649b687bea81f0b147848e1b281e0d341a8806f0519503e162818d02a2052ca07541380de493a0b1d28902c5504611b91450fa9503e94b93228e031c0478e540d875a067c06291a3060d502e3aa8618a8133db478581051f59501e00a80d4a80b10fc33e54038202462a7fdc03d1ff5500636f905721ef43dc9af46fb87ae1bea9ffc0831e394ff60418f12a7f717046fd4257875a095c7574e518b6a3942907d20f22114fe61598237228938963608e24a28b0f548a253f7819609b29fac82701ce213c14153f3827e0ca29f8c10d27df02a4757c5b11d5d4fb603588caa7af17341e9877727ad4fae2e29190a7d31684251879aa7cf01e496c53e5801608329f1d1d70a992b965728b99107219545c75181a20a205c0919180a1ff16b487f53e185060dcc19253df80820c1a9eecc7b174239ac66353db858e045c18353a7a74e331a9ecc7770f894f5e37987c4a7ab211c413531b8dbe4c6a9e9cb6d20ae30429e8c1f506a54f3e63c9057173d4f360c592379c620e528a2c6f7228907b62c1923703d94e9636e93a4a7973dc40828fb2a50f4a1c12547019eee41fa37dc7010df646729e3c0a9017a069c2da8cfaa78b1b1c13853c3885e11fa9e0c5cf0f0133c62708cf0a77f0c1c1ca81d70466092a9ddc23f236944c6898854ca4a310b423f4575a1f2039c18e857503611a761ca882f0d3a494297dd2fb17854ee688887dca76f45fc894866b054d4ed61eb8701054e19ac75953b18f3e0c329d6c6f3262d4ea60fa80df0505460e3619182a74f2ffc0fb8c7aa74b037c8a34e498b5a39229d0cbc301ce2d7a9cfc42d099d35e61c083891af14e662679299055d4e5e6d39395a1ee06ba416cda7105a06ba9a9c5d50dee4d4a9bcc57d0b1a12e29aac1d706194d4e0809146a68f07548d15155a6be45549e453418f2208ec1ca431d830e43e4425831d10bd415e2e290568aef15dc142533d973a22c45b65311875e1e1c42287e11c6a0aec9888cf6a66b1aa411a824ca66730f47238b44a65f213c1455219a43231da993c0d123094c8e1d68395060e4c7e0f291cca62f174c3e15311860e16d40eb9347034d1fc63f88848a61730447238b12a4e349c460f521781fa485a97dcb5f1d1a2fc297cc23304dd4bbe15d885ea5a30f040d852c581fe4b12964c18f058e441a960c5a507464a040cc51f181f647c2956c77706a14a9e0979378a5430d7c0fb92939f564da4838528783ae0c1a746c0e707823a32870d36921c14a0688f8816a4ef211c40d52719c8e2caa937cb2b107232d2936c1e523a549868ee800b23b5495e87584cf24a303dc120524d8a0e0c2a718c3ad04b238c2392c2750e4a09b2924c0790421463611a918d1c8d49164258814a46704a409780269e9b16b47a6522d882212ea914c74923bf0ebc8ef5223875a0e24178826c83430eb4184830b03ce06848888618a433039c5ce521781ee009a908c1f522e5482e68b8c3f1c7e2d1a348c38906f60e3c348520187120dec18451f181ea009a8e8c401273d32f665e8141170d473e184830b009a07ba8e4c6a9185547162d085a5166d46ee1d681330b62069c135830ca36b124434f51af973a39345c751a3858e009a8cec3ad220e44548cbc2c90c31396e2d684111cb614728c6d2d110290c76141831d035523761d085a511ba391a8c2c5b5034d0c3e2a9830ea3031d241875159902605fa74ec7751d3944d62d684b0a2631634265512b80920c3a894c2a721c60aaa247c48d091e09020a2c5830b2a051425b4691a22a1a441ca510b80924132871c075249d417e3a48796a0bb0b241ca505b87fa0ffc23e505781ce06c282acc7901ce2e7a823c5ff0bf61e02811c2c9061d406620093229d730eb475c4ffd81062ff27fbc08b09013fce00e815e8e831d0430c4ff180d620ba7cdc1f720f13dde037820c9eb3041c7b84f4d882212c27a3c0a104813ae61378eb785d60e52759c5d707b21f12757c133034d3aa61d685b501a2069c17d82709d3b1dbc30c4e358d5e38d274ac23b24453a4640b81230e92148a746c5c3036139fe1d980d104e539e60688ffe9cd7039c4b24e6787a20e52731c0491fe1397e0a485c3035d396e2c684b09ca30eb409980d1034d393635393329c9302a49724e478b4a4dd271fc8910b4a447c9ba4e398f221a641ca4e35817a0942718c19f060d38b637486ef0c3103a616280e89c5317342684e25875a0acc0f3823704dd388621685508dd71bac37886188953139c2544e1d888248aa706c107208d) (ReplayFast.packedGroup 6 0xf8c4e44eef98ba2f445c380e7131d27264e493a116be04fc7c749c99392263c07392d917462e640418eee93932dd4a2c8bc287734e5490980f307960f1c1dc83831a3a0eb47d48c5d170e332407390571046209c406880b13922f441d6808327e1272659583a314e6272493753b5912a40168da8618939302a44e44fa981e60f2c1f183c71f5203cc1f1943901e60f8c1e5838103ee2dd41af8083027e40449ef8f1c9f534e845af8c01185204fc80288bb1f520c647de5005a88a40129cac0f307960f1c9ff83e32885484e1f080f29ddf1da40a18eee9f870d7c8484163878a17149ca935e81e703cc0b18fc3056208dc5fe808328453f0e1f78fc3075a03cc15883f302c607440e2818b276a081c104881d0f1a1f547128a1b24254ed60798fc30562058c78883ad07e608dc87b87d517fa1bdc8c5912900ea19845cf8cc506be04fc0418ee71f624b240ac5213a8421e3c3c886189a830d246a050f78e0a45fc33591289f870eb407982b107e6058ca08818d046e1e349da881d2426438c03c882e82c703cc15890f701e608dc15280ff046e058c7e150f787de0eb407982b107e643dc8915181801600541d681e704de09b436680d4a1ef1c1437b87d490630f1487b4163875a058a094c2c5069903ce07981291062457e1b18f7707de3f0a7f8c06d1fe13f761d19180906304a4079836307de20c47ee8bfd0106457c62e8b8701ce4d9e789806b1f65457e0418c7920aa07dc9fe806b1f493f761f78fdca263020c89893fca0e702a4a1a4fdda2623f0a418c0f302520fbc1b193cb17fa331412182d3010631e40fb93fd203a4a5c049808b1fba10fc014804520e618bc0f1883122be4d9a473c3a30b4a239a9fec1f71dfd4f36479879ca79707940458fc2a527096c1ca4fc3a7fa2ff27c1d3cb1e253d2647a8da08eeb485c4654317825a485a094c317075a03cc1f990ef1f863c447c182c502521984949821100ea50c20d0ced502163d22094cfc301e60c5c1d681c507e63c447c182c5025201d403c83510342135682a8774825307141d68f111f060b14a16818b21de0844304866717fa3ec49e683950532473409481a70af615fc26a4f8383ea083c9b6820d26d2198403c8f83178631745ba945981060d7c09f8ee69f073e0c4c780e728b22e1aa19d2930d1150c634493238e36133a949c3ad28611dd676a87751f553ec66a18e1b045238aa7c1cbd127423e0c949831b1f613b1e76a81071d8d3f0e18b942f058a50cc18b83ad285e0b140c690ef00f206cc0db814b042218243338fc326460e5409a91cca63f122c26a4fc38b261352788c06f1f85264604186df1e21263e76a92930eeb08a47d74317862e0b141a693df069e0eb407983f328be07140d087750f77519c70d4775875a0b14a2e41a1875a0b140c593410ec226444c793a116be30a4600878d1d3a1dd43b787bb279a079c98f81a0a8cf37e410e8d42a8bf0b141a6818d0366052c0a893df17fa0b141d6945f1e12386c8388fab043204141ca902d04b23daaa2fc2c525394c7e31c8270a53b0eb450d80831dfe350c10b8395263e3bd218bc0f3062e4a74a2f54659f5622ec80354638cba1f12a30d19923ba09caa2fcbc318ba5166041835f1e114a7666290e917f90c5e079929d1f8601b40359055198a3eac7c183171f49512e216941d8b9a132a94ecfc3226301b49f650e983ee0d7c8384fc3875a4a5c944808b03ca0c1c1c4826c81e70fac079428b8b9a44c2079cd1d056e03cc87482c505164a741f8941d06a219ac108807500de3f0a76cced11dae089476c4fc3858a0eb47e186892863079c31983089f8741547e1541d87e24a7468e80f321d20a2c16283ad00f217b41088609286207140c5942d283a0e5412a93db2399510672c8ea7044a37caa0ece591d4e08a46b4529d81e60fc4a2590e9058a03cc68e828b28620fc40c683ad253a05442f6941ca53b063416283ad06a219ac1088075037a16242e8839504aa4a74900541d81063c7479e8d69044a0e5412a8efca5f719ac03a821085170b140fa82b7075a2f0c5fd944127422d7c1e0943b18021e341f8919325f6209c427828b05061b74119941d230d510615b8bfb03ea0eb41f881bf15f25104600944b9a7603748a783db105d510616283c30dbe369447c884d1bf60a2c2e080df1ac62fc2874c0f321de0adc10790d926da3ddc10693690cc201e4a25945907e21efc8748c6fa5b231ba874cfc3288248640738ba325b21b7c5cc876921d151669ff83f10f7d512ea1780f29f873b6c7e182291f7903ce63c83ad28960b1407982b7038a0d3c3b094590f1a51769e68eaea8b71b7426754599a3e500490c8c29173950061e19401173d512e0798bfd07e2512c66254579f7a5156a278f1ca8970d7ca2a8b750106512aa2ac35f03ee41faa27c06b289e022aa29c68911d619743df54518cba1df2a27c00d0205510ea24944316ea020ca26c35f289704fc808920f1e39510ea219438a893510462e53198dba4c62a23ca7321e20432a22c5c5078a40440d78319105223fc6d3544383ee5102637cc5d18de31f45ba81498b860f146d08149272951066618b87199250ee1e09400a7ff2f0c5fd8bd116be30041dd940081e70634a1d82c5069e0d340aa93df07e206dc5fe80f328824ffa079c3ad058a4d041a7878d0eea)) (q (ReplayFast.packedGroup 6 0x208c4138825109e217414486dd18de0b1418491cf0c6e1ca2637c84501ce08d40c38571075e03cc9d38787074238d43f08c6f05760c2418588db033e12ea037c0e720ae06ac9e98c0102720b140418129288a0d44335821100de3b6a395cc7901ce15c41d781bf288651d411a89a301e60e041e38309239e4f4c31b8827109e0a2436e83e10e55521605e86af049d4fd6412881302f1268ea3789a2a7bb020c5ff49a393461a842b88c79075e06fca3a823527ba2e841d0905f11de211c9f78250a7bb15c41d781bf18f2268c35094750e924fbc073823528864f741d082511086211c87c88ef03624f862b6879c98df2f9c6378cb4a7a7415c7358cc8934715c41d793ef134531be09f81f706be4f824d1d46f01e615c463c8749037e4f4c9ee82351b9e4fd45cf85710b6a03cc9e993dd074208d4a2180e728e20f1c637810d100e43e442581b1051216e436e89a298df039c0418c6f180151c6073944328e22ff4403808302194f76a218ba11a424f745ff53f5a88633f45c78be727bb415c0739472a74f2e849ee93a727e94f4ea218b6d18862eec07393d328e7020c2f8c5f1021915c62b88b46a6ab0fcc1e581c4a5df16cc36187a88ae3061497783b1290a528463c94a30f9251d41cf80b9046a4d54a4882bb058a51cc42f87890ae2346c9ba881b108e49d435086ab0f5216cc67e54a791fe20a46a454a58f161952a51c8a125dd5286977949f8f9e228293bd27704a152760fa834e8aef0f0c4258576a5df4bbc5a3548f8d423ffa977cd1d18f2523c1d2948528ea02e411a92ef058a5242a4dc3f11fbd52660398158a91f523c68e5355873e2054421819526aa092aa48c39f06120c2c0eb81232921525e93b8194a91f31e41d28185290a1e1c1d19475017208d472388151036211c12581d706120aec1c082c510be51cc3e5948ea92b02e4a49c23504954bbe11a80b9073e06143c38e47102a206c423824b1162075c661830907764bbaa48d45f0329523e0c287870746523c05c82351c8e205440d88470496075c18482bb10be4eb4a39548f81e62eec60f8083291b0d7c0fb8700a6ab048c9aa548b809647d2a44c35f010605e2a43d1dd001647d2a42c75b28f1520e68f8d1707861b7c14453bf85764efaa40c083178551e6a3c8b469b9f0e846e791ff1c6951fe3a49280a8fb17548a3547b8ba205540de5479a8ea1d249408d1ca8ef19a43be547581e630faa31c78928c551ce1dd83c3199150a61e090f9109606c414485b9285151c687c857520ae3322957c2c5255d51be1e693aca8db19ac3be546ba1e623faa34c6a90f2d3c0e6218b6d287630f2637cc6f20ae07d47815281a502391aa33c3cd0f960fcaa31c31520ad517e93b824a862b208c41387e1109e0c52a2ec22520ed4f3640f93cca8b302e4a235445858a04a497d8350a8870f041e18ba2a8730f34a1145fd8b26028c24885fc9e074c341414f01988202e45a44ef39e023bcc1128f02a86b13443778619272650ce31f84b0a863163c2c0851ea8471f2c9d6530b98f62c4c608930b284302e440d8847049d504640a83c321f2415aa07c8470495501e2eb9110a7fb196ca3153ed88060ff42924d598b863562859d289007e501a26ac4d5206a42cc78644d589aa0884113901ca7bf01ac03782a4a7970e24179826ea65f0eb41388305034d4aee3c58d3b01ba175c33193b8932309ac0d340f381e60fbc4c842ff8f160eb42db8dc320520bfc17792bb034d4a4e88493ed011546067899079043240f2175c3ad05d64a4a26acef504363bfa079c0f30f161354996881d23022ff2909c1391b21460607983ad09aa0f2415883f30f921f3c11b878b24260754164932f279606fc9ef82a10cce493c00d8079230206f402c857b27fa09ba9efc3ad07920ac41f9878b259208dc8c591290c124f7a9e5c4d507920ac407983ad07e61f3c3e4932f0f16484c16481d5259208dc0e285b727ee4f2c333924f00364ff413786cb00b14ff616483ad03ce0bcc02c87a8a7ef0eb40f293f6a65f08dc1528101265d4f7e8f881e504da09bc067922127614f2e15882370792462c894860925894cbe68f927990622e7a909d2c9046e0eb41ca805718b61a84059826f019e073c0f3921324f24cbc6a05279a24623ac6945213a42601bc93c924ea427015c3508583032208dc152806b2702009a26ac0f309aa3c463e488a089ab2ff426a83f113232284079498f86be331226ac0f3075a13540c683cb07e61f3c4c782c5268231e49098f11253a347c4c88d16a53b199c3835213931e0b1409493df02a2052c0c68a1b253a020ca07498f98f23314a1790e889ab03cc3c583ad24260fcc3e781c50316263c162839527963c4414c932f09a94f2e68f8c6f173d484e1e380f3038a0f8c81486c5131f512490981f7173e0d7c4c79070a42731f462e921316e94e5e2e987c30f821be474e5395875a1d6436587a2a65f1984a19526f802a0832637c5c5078a0b141a781290ec204e49cb498f83ea085410790d926da4da41068f770cc201e44c780e718dd484e1de8d1718f207dc99743b98176065a079c0f307920ee28acc3a310713ea636e935e9f1f456441243b981e60f341dc4eef874644124e4c42f099d0ee607983dd01e60f1c1dc821503ea484c10790d926da4da41068f770cc201e41e383cb1dde) (q (ReplayFast.packedGroup 6 0x1862943d287255b03cc90552a1a30a31ba943cd1d28ea01bc1e481c501e64a1c89892a1168d4a9e27a85650b5a104428e52a1817223747b586af131e4d4c5f352878e9248669408b46a4231814369432191ea3ea43c483bd030e43e447a93c90642037c42f8233055547a60808d912706052e0a8814b004d46161c491678202364482f80790549457e1549383040e009a190c3bf0b8a369c19081aea2634494831505d8f1e4172892c04700920c3282fd05f0555418e8fa80d3002a08f49c1905f854a3e6e333924e9ea330fc05c8b469e0716b48b347f58fea22fa2bac575160e02ec61540a181423d42763c08315f13836944803f002a034a5c3c0831775268e0418bd083433b1c08481a0863f16dc0c5902925761a5406e406f863e01bc4b7c3ef114115d605c91e8863f0c7c0df857491df16d41d792a68c1b4a5c94481a68aeb0c7c03780f306c60f741f788ef282a31e42ba82350c1a2e841e093a68c1b08d403783ef07ba0d8c1d7860d170e2f4407380832852201c9f8460d87421e1c11a806f07ba0fbc1b194150f1a03cc1d7818b077625bc9d08b5f2852061c73588431046209c0998e350fc2213c5f382bb051216d41ca86dd034e027412091870f7e183430293c092df0fbc1f58f9a8aeb0fbc1f583630ae923be079806f063e0fbc1f58363075e2ff461f8c79046a510c04193a70742457c7cd8b8701ce51c44678f1326ce02a467c9297230915d660f8f9b17750c7e03781c501e60d8c1f583ef063e0f2c63c8b47198a2ff4a1780b9010607dc8988f6925123bfa18fc3cb1822307c5dd942f1f35039627a85250a42159417c406fa0c631e407980e500de1f3c3e48f03046a0c7a2b8c1f506990c7ea21831f173d130e412831d902605f2072cd1d0ae206fc18e83cd01e6449463c878d075e51d411a83a10aea1aa407284c307762e1c162905e89870e843c383af1d5e02a499e884711de1e6c3cb85730e92383426140e58d520e8411a8787075e062c0c380e70782039447488ef10be211c4d140e5830e0e843c3879b0f2e15b43a481b1104621143f082bb01c915d61d08c79046a1e1c892831d0ae20ebc5ce9219030e0f042ba88431d5e04cc4b79311058a208c7358cc28aeb0f040c390f90aea217c74681ab19860aec68381392559417e75791df12de47fc82f512580de1f2c18e506189a2133c2489060a0c706fc2b8431d8ae206fc831831ca18f399c0f75063858a15c47e4c3af01e63f1e7e38eae905b17141e2882c9f8f0ebc7e1c19f1f77399c83183069f73228c8ff9484863b347403783f11f7215c41d780f30f0e31e461f83a11d5e04cc0548235288615c41d7818b1a3e41549e78b9f198a0c74411818728c6210c3f08e1b277d3ee61f1806e905b43e447a882c9ccf0c1c320830a9c731d842aa45fd8baa133c26581b90bf9383615d91de9b9f01ec0af49a385763abc4b7c3af0152067c94348a5a42e0b1c86347ef8916134437494348f631a849724713858a399a2bbc72b20ad01be450806e863f039c68f9483261a415a072c309072a075c119824c80df03cc0378571075e03941e6828785720fca072c06f0ae206fc07989a301ca31ec5d08d211a3208d4a2180e71c7103960798571075e06fc03789a301ca0e8463c8235050e2e745d186df063e15dc42187128aef510c3c388f5109615dc3d8828528921d84908431f8dbe08d41d0878707020f1c1848b8703ae15dc4219334850f15c41d781bf00de03cc7e140e59a3a15c41d781bf00de0c7c1e6947503161e3488a874901e60e8463c82351b9e3ee45ce9319171e1aa42da80e50fde21341448287077607d45c39193025222e47e38fc90c7244923f7c3af108a1c4e9f7933c81cb25bc98c8b9d079a1d2407285d30916461c3e0873d0f2e198c37c88ef0c32229442387ef0c72432499e8e0d0e253ee611a83a1079a1d24073942911d251a411a83c1030e0e847dc882302664c427dcc3c11cd63a3466191931a0d0c7e0378571037e03cc4d1831f16ea2e845ce8ba3046a510c1d086a90dbe417c47488ef1096211c144810726790c7e0798571037e01bc4d18749254208d4a2180e7255e0c7c6908d191c734c6c82b431f81ce510c07989a3046a1d242b883af03160c7c1628e391046209c87d884f050607d41a787611f7230a468d4fb987421d24a344e398742039c11a9057036206ac68d856d02721aa4094879d03ea4dbc474431f93460e843c380e7288608d40c393d32892208c413813f062a1f8442782bb05060c7c7dc86391c721b4a7dcc23528860a2436e87491b9e404445d8f851f763ee40ae86a90b9a152498f8cf6a55f039c0df9443046a0f1c9e98827109e0a249578d210dbe3462957c1bf28860f1c9e980e7046a061c3c383a1289204fc18a83e128c94a8663d8c7d18ee0e842e283c50d521e5c47490f911ea4fac0d78da718ba04e43b092ae9f870ae41f983c725422f0c7e18c5ca543039c9ff92a128913b6e30e850c93473c0c608406fa8de01ba395c82906e901be4d1806f1db615c41d781bf16ea03cc5af8c6f01060b143954edb8ae20ebc0df89a328ea01bc0c380f318de0aec1628c79046a510c9e993a710461e1c1d087e098df0c2431e91ce80df15c40df806f173d1caea468b8680df31e40738571075e06fca219475046a268c079872b00de) (ReplayFast.packedGroup 6 0x4552079c70107e2268c1e4806f21d20d6c19080f3173a2d148b38d0d960e0764354902d2626423a5cec70113460fc4874832106b60af41e4943522ce2e1e1f8806f170e5132079cb470f960c8415e85a51a3e0efc07988151bdd03ce0c2839d0f0e217c11980f28233049c784811929350c865a394632416518c1ad839d079244741908ae5846e50ba190d0f9173a385c70d832117462b94686865519fa2e668ac911f1c992b961de8e5e864323d41908da115ca2e6440f865511e646baa31c3c90f962d1ca328d1f28c620547238c3ea8cb447468f9463873a0c845cf5167846e459aa17d0f70e0a448a88ec3a30b4a20544748b2aa1d301bc64f4b2b94e644743cd49a38e020fc40378e1921d2321c59589a3289943a638083f107c60714a1790e8a89b049c784933d293543a68748c788e031c045fe5271846e0f548b347018e0201bc1e483f3056249c46508cc718823c041ad81d9288951260939311032951167b99205209149c638083c907e60ac48988cc324e2507c15e806f288a3b1c7e18fd51e3951160379399286b0764a0a5399970e4e62a0ac39d282a391aa10c80d0331507e037941ea4e350d4661c06f190e2cac6618c1f24e21aa40ec9420a86b01bc1ad941f963e305c71f8c9ca61701bc9858c528bd701442f55415824e4c4640c885705c94c2e60881d926151c06662806f1c324c449e681f71ffa1c0208cc04102314f3658994812733049c78e8fe5267b4a5c0208017026d4c460378c5303ee020c38052a18d8e3232898c2b507920fca7e1cb0703b2412270cc06f06be0d846434e158c661d7a68dc3c905620fca4c7c8f121e637ba4b7c00f002e022a3cbc5a507464f34539475984e609bc395c04920a509160248047060d04be6628d1f0ed23422079c6f702020f549cc406f80de25bc3cb406f80de1e5c9f7879701e609140974575876231bc3d4424786160134184424587620b143ad8c6f27a504be9f883f10f2e01bc1e483b10f164cb488a80f3131e386470a85750b6e06fc68d87590f5231bc15d838905920b1c4c481a71ed60bc409780bd205a091c122872b0d924a82395cb8f196a33f41de872b27d526260cf855306191d66079879727e2263c1f88575037e346c2db806f07920ec43c5932d222a1d4c3ac879f1312067c7e1949b07120b1c89888ef25435054155905f00361bf2898c16127fe3c240ac93109313069c4c4933c8aeb1e5c9f8898f01e60fc403783c907620714a0f91311ed615d42d992a10f51507e3ad8796a82b286c96253ff802a002c06b53f191421e5a9f7c7c9227d4fb6010801301a54f8e2e283c5035d4f4e1d8875b0b5e1ea29e4c3c527914f3e341842f09014f062d684b90b1a14929dfd0c700860c1a4c7c98f17f9267e37b91468f2f34744cf806f0f2e03cc15a81bf24153c1e10f8f06851f06343c6828f01b94ede82e8618933f267c16281c501e60d8c7e34cf78d5e33da956c5d7020245324cfc79700de03cc1f583f1133e2ffc4c793bf037e4f749e0499f80de1e5c15a899f037e4ab24cfcffd0f2e0fac1f8806f056a345c07993b70d5207145fe898f1e3a42d436b899f11de412404592ed00d601c483f84cf04363f2c85853c182023c747de8e0d020e3dca9dfccc717fe4f74a268ba0a76f03cc5b68c1f289a2eea9d3c6370c660c329d0c42d1f5108be0fa822e9f5317349f147978f2e0d8c7d4536f82024c6a7d4c79700de0fbc89f8fa8a6c7050c09f8b98a0c71b7406f82a89f532ff404180f320c606fc3cb8c3f07ca3ea4037531b8dee0aa27d4cbfd1a3e33145cf93eb027e209c41288291016204c47f948902464c6c08680df1f5246169b182a8a257204c41250638f2e0f7403781c5230a1e5c1f283dd07de01bc079947920c63d447b85063a0c6011c89552198aca13d48a0c411228147fe31c86d283d307a418651e98f7248628afc1d303a20a9a7e4c2c51f8d1e5e8f48797058a3f22467d2c522bd1e5e68e806f079247a41d783f3119e1f54382879700de0f248f483af03160fcc46787d50f1a44542d88eaf0266477c89293ed1af11e5e03783c923d20ebc1f988cf0faa1c1403783c923d20ebc1f988cf0faa1e5c1c493b69163124481f4797a8ea1d2403783c923d20ebc0c583f3119e1f543c6839504663abc0548d1707421aa445891ff0f2d4d9e2e787c4a67b423c81682491ed53f1e1d78fc69a372db460f813f170e4c62467c06f23d2233c37b81bf00de0f2468d838905560a9c03a914b17fa263c8038cc5027e2e7a68dc1bf075e519c03783c90616048c0798c3f074201bc5fe898f1a3e331468d8b9e919f01bc37b88ce9ff34d7c1e285c51ff1233e8f483af01e630fc03783c9119e0e2417a82f326360aac153807517fa44a44c786611ed640b48469289263f089c78448cfa3d203cc0df83af187e01bc1e483f303162ff44c78e1b072a08cc4678cf911de431c0cf89891ed640b4124908f0e424234083821b283e41c2863d0c7060d4c6e05480bd034e16d467c4d1b810604fc190880f02f12e766618d1b06422e7298ccf09241e401a943d46b0f6947a68f48d1ca4b31e4492c521985360d3a8f4d2ad00de1bdc943806f07920e940e282c501e648643a4830b0612473c0e7804d0c0247a290cd21928e94a1e9438d1ca623059480352af9c1a3c2237ec6fd0e06)))) (q (q (ReplayFast.packedGroup 6 0x3d461f5802883c70f3c0f14bfb97f6076461e4dbf9e7e4c4c9028dbf11c24f0267bd3331a311ede8748f51187e0ea403787b727c233dc5fe81d907d640f267bc06f07521edc9f08bfd03b24fca3dbc06f19ee2ff40ec87b7015202f485a8cf899ef0ea40378bfd03b22b9467b4fe387d63c4c99e8fe29ea330fc5fe806f03b23d441d593e1207a0fac9f9cae520913d465fe81d900de02ac7a887b6a78f0d8482450b5875216d40d383eb11c240f23dbc3eb0f6d33dea229049216a02a447093c7034e16d467b50b5a16a4c4c82453e19e7e4c4c3d153dda7ea06ba83cd20503d6010c7644f0197fa2d246208f01198e076415e835b07365122140c28120f14f660aa8d90a79b012c8ed539989f6152a99bc5b1207d46a633491a8a66b209442e8850a62308d41cc87e09cff1b1c73f4851857a0d749f9479d873a1e72426d40118f106ee354823507421e1c0c381bb05122134428884521f620a499a81b105b64f828e4c823104e1f8442782bb293a0a0a67bccf70d4e472267bccf7187920f61da883ca6170ed41ca52ff8c7a1b42979c01f0032040a2b8c373057615c414152bb8b5e4aea194c35d06514aee1d383cd0f1a063488a87c926d61ae495d52af831a19527b0c3bb1ec14a861cd812724274c446f7520b891616b42cb873d0a0a1d7c31c84b897330e8c5cc51e9808e04da3a2c74509fa0b42092c2b107920e9c09251d982460b928d7c2cd069d0b9e15e82e6a2cf15ec97f51559e26042c7b851458f1e0b3c1ca512f803a003c06a511da1f223d41905105874e1b143e790b78b5e44e2854c3cb21230d941f9508f9a2e138467c4775831a1e2c2ea85b30916165c88891030d9e13e42828775225d422601f80d48eeb033c064814b0ee93fc62fd8706872f050c1cb42afa1f223d49e4935f01be1b741574fc387de3daa772c73b0ef93b1e350936a9d630f4c9ec4e5f8cbe186270cc5b30d864b9270bc7c71a69214e42b88529a1b0a7c0ca42e986ba049c0ca881910ae0ba43a485af0f492e1e2d7936a93470e248f4494b877a216487c8325035607d406f82a4863b0c7440c4949808e4bca41fc0a9291d028614e80a0901307d41424397877e1da48ec8da0845f1b743b087ae81f71f2c69a40f384664512055cbfd005301bc01480ab01e60ad407d8ca116924f746208f011a320e6c1b0812703b2065440d8841108e08c4388824e81f700a407982b507e202ac037941f06c203ec5838b450d523f0c98990b481f701bc847939881e702ac03780f301f6482a08cc36103b246ba07dc0ab01e603ec1b0909081f702ac88e80f380de2c7c5729166815707140c6802901e60f1c0378237074e0ac41f980ab19420d8408c40ab81e60f1c1d38029056208dc0e2806f01562e1c117894912963b1c1b08f0901f62024136863d072d202611b92890202351a07dc237222603ec686422f873a0f1c1d382b10b4a268c117898f0f3508be41f8809010608ba6a3c20705492e1e11b818d00de2c7c2d283a31346020c404883f045e1e6c47890f322b244145398c8d0152444c13686cd03e2010c6a18f09072a059c77281b306820a92117c2370d42444c13780a903ae043406f8711045e0a92055cb8727f22d141b0921301553436152820725112e1e158823700de451464e40fb81f608dc0c6911304de4a240248d4723e20b2c1ca49bf809226f631b81f08f6f3dc4902903c872f010c0f841e3a1f223d441683890641049611b89a311f2208c190402981e60f1c3db839707e207140148b4900de3284093836127ba3c747f28041252500a65a3806f00522b9464f8ffd024e3c747f8812480532e1c0378e190052020c09380ab0272232c07e81259e3a4a5c7f240ab8106049c75840298572090c4de89bf193a328c04186df1e3a42dc99b907f252607e4014803f008601040228f7320923f9485480ab0c5e04940f14b8780de314c1b093cc872f01bc1cb8ca116924f741b08e16872f1edc079806f22aa397ca0f8d0d073a2cac1cb881b108e42241b08b869a1b2d141b08d0c872f0f1c1f983971656206c4239089187d45565a3915521d1397e608930b0d5231da424c63704e11ede0378e5f056e1edc6508c7b16923104780839b086b422442490f308691ede72f82b707e203cc1e381c5168e4eb41d180f300de1edc595881b108e4a84844836127314a860378c1106c2423e0ec80b928891ede1d181850f0e01bc6298c171946391c11a80830baa0f0c40a881b28b223d442f884701be0aec71a947b1196323464a8151228e17048b886dd0f6d3e761118f9c9cbf397c037908f163e482e58381d91d8e0d848d7cf091faa40b2847ce5f00de46bc70c908f22cf305c05c808322cd46be70c9090a2cf4abc7b5508983b2525272fc0f3078e386472f81c51d8e3c24949803f008601147b58271211212843638b369cbf397c8aac3a701e60f1c1f9911d9c32423e0378ffd2899397e07983c71c3201bc58f81c501063c24949803f00863dac13880bb254138660378ae586c2327a079cae515f203cc1d383e7177602e45e8806f17960d740938f6b11be3f7a70bcf09024e2e7699e8fde965716946f74ae581e60f9c1f48e19212103ce0798bfc93470e8c2d2880d21f62caa079c0f31a39046670d8395169201bc65093dd023103ce0798cc48e030f245724321878a) (q (ReplayFast.packedGroup 6 0xc5e06a81e51fd60912181c3171149097e39093d30f9606fc99383a50baa406439381b3037203f407b8101031a0fbca1590091f423fcc2fe84cb05160e349a3858d06064aec12f80510a421d248458bbca01304a43e583a50e4e1a0c92b90091e033c0407851eb8ad6173432a901909961e3c21b91eaa8d7157c55b546989f24d6a314c2c90c5151962438aeb08321e4434c9054a4af17540c684f5085a481c92b905d0ef91c4e0c68712a8c7246426b8914a8b3100c30986090efa152aa29c4030c2618243be8554a88b511485f8447219551360e9826ea8931114795544588a6117c85c508ba1163c2c111903295772b1c26b8abaa86b44948ed542f8d42015aa15d369051a3d8a93cc3c506d13e7693c8f9d14dd424e26f84e519a53f86319863706113db68498fe11e163db4250810b15654fc69f88ab6a83f0eb407e83cb239a41529e5cbc71f4e2d9a8cbc3ad279543ae0088013001a17542fe90eb232d3fce2bd8ff2977b29e4a0f85bd0bb622ac87d8afb26fa205c5de541f95fe30249408bbe9a7b16f469e541586322f52a07c4df17d541d6819907504323c2aa00c5b3096114ce2ff8532a0134024785816b211548ce1d7934706160c240e79232a7e716d42584a53a7e6294a9fad16106194fce51c8db514b94fc626b8ac2a79b4d8c21e84cb21d616342bf86d90eba14929d7c48b226a49a4265535b858e4d6a308c6110db2009c3ae812d0a492bf62ce859f15f9184630186110db1103631e840ca6c717ec9d74fa18cbe49a434686030eba148c09a8fa084a716fc12981aca67b453c154533585fa14928eac27104de47541c48244a1c3458487053338eba0c22993c59d0b3e166c59e46298eaa18a2822c07520894c5e2ce859b15894aee2ad855f19b946be46d90e18a3e0c1428e4fa1825a009a575c4870822105c36c400d801a002c081450b8a163e8233fc67f017602f457543038afe16340c6851f0a3a04d40968303222a485a83dc135062d414e9c9801123e941162e990e1051a0f4c3e25027839e18f481386d89feb0eb47fa5027875a096c0f290528edf0f4c3b791ae9df316fc12981ae9d6f3a743e242f785ee3ada3f3c78d058a1f9a779cef9204e407c10d82271de5409e77c8229043e3bca80fcef70442407a77ccef9204e085c1118ef2a04f41ec10c8f189df34114813821d1df149e627284d714e1491e2af8be0a417191c33d5077a41641c483b82291dfd482e9058f0d043e3c22905c221043a42328f5c61922be2d128d1c07300ea04a288cc46908de1494396875d0db143a62c6848b279a147a847c3af0316415688a9053a3460e527fec6c71cf13fce2bf84ca9fc33c2c22c90929f6f3db412490329f4f0f041b44f9d89be2f6a7a8c6f30ba601ac80c80269e7f1d542924f018ab63304639942b17e93b1e7638f0b02e23f82452c1b311493b668048f0b02ca3f82763d08b1e1205cc7ef4e6b802a3fca13dc3c1030e09ea64ec18d193a06f26fac5831d8e01526d5c5af231e1e92572c8eb0cb647aa472cdfb2232393213dd0f910b2217c0d5827b06491ede88c879a865f2b3c014c06f005106ee1ca832f054900a63db83cd227e00a42e987c10ec223946d540298f6e1e3401483a9079a062c88a85d30f82461c37c86ff1bea1b7489f88e523262b941f983591cd606ea572cae51db137d60c58df495cb2b945fe4ed991ca1edc89f919300520ea415c8e6ba0aa2e7c7fe8c791a120f040a08fe302464c9c8474cbda6c632f26fac5b7277136ae64f8b9f18f233141e093351cd534661de933499ef19043af4cc387a64c5a14cc299068506ee82a81ba968b4bcc5a286188377345c64f8c3f173e31e468e83c103753276147839497f70074a4c431f87b2062c3c683b7222a0c7a147c345051d23960df80288157414c0f8863d0f4500a60e280ab00524aec3db40ab838a02ac3db83cd00520e9c1f9806f1a7642a419f882f01fa23946f18bfa987b18dca294bfb9ffa02ac78948e58f6e34ec1e68029074e02ac5fe806f21520fcc19e91810f6e0f3401483a7015601bc1f9807f11ca43a2055c3eb0155007600e801702051d0688887410b2d02ae05581c4968b036c0108102960f3b641148f9c90b73e547db82271db102ae3db8029257602aa34ecfa71f2a086c7db429d9e7e4c4c3d0402980520712147c11d064d00a601483ab0f6e01bc14790a90f6e44fc15c428f81ba34ec0c683cd051e0fcc14e869c851f175c06e8d3b05720a5c147834503790c9e3a182d080531edc0e280dd0e0a00a214ec78d06660cfc1ca829d105d00a69f88bfd00520d645a283e50f6e071406e8d3b0ec23d4499683cd25ae1a74193941f19410c9e5fe8f010f0e330c15e8bfb077607dc1938df510b620349888b2b160d2fee5fe8b131b56304234ec78d06660cfc34e4b459a322d1464e8c3d19ee2fec1d194150172206c1b9940ea2570ecc993494b827e252a7f1c179225606aa6d5c1d9248d1ede68f87b721d121362d883b3019636aa3dbc7b7109a20f4847484d8f6e0e9c7f1818b109a0f2415881bf07e601bc1b282371c820e541979278a14701e48a54db19b6209b2426cfe31a2e06fc4264fe3838a1edc0558bfd00de020c472c5d507d639041e5818d1fc63c4c949803f008609c481e82e32146482c47250578786415a85ac5d1244d) (ReplayFast.packedGroup 6 0x1204200850f0a2206e2071c3ad1ef60ffc25e8469226a3fd40f38e2d0f1e0b243aa80e3061506e61d68f7b170a0c2c0f381b882a3107c38f86ef0dee1c6c07b8fad07de0544181d077248e0c0a7d6c41f0e3e04a41d687171ef61c6c2ea818d090e121403384bd07de105c716878f05921d5492649918c3208ec9da45ff875a0bec4c8441f81ee17642ff8fad083d40260f29388883f17fc07b85d5228e04a41d683cb07de107a7fac3ad23a93b66a228f2128923cca2ffc0f70baa451c8e88129075a06344e484d1099e164c248849308621f3c15b83cb07de44542ff846f0e5a409c44a82c90eaa0c222ffc0f7025217548a384cf09a2164c248849307960fbc1d682b7031a445446587cf0862474476c8721204e121c9ed8419004d04a607b85d90bfe04a47fa86e90dee17540c683a507960fbc465856b0a82480c26684010b26124c88a9389048204d482e90090eba38b2804c58d0afe373a7fac0f7025217fc2ec8fad8796232c2b58541099d373e9fa8524825303dc2ea85ff07960fbc1f881bf1b9e1c6c37b86ef0252480c06c815120ee491ca048a788253232c0c6807b02524bd483b924714f2389ca04865501b1373e07b85d50bfe0f2c1f783a5228e107e2ea91d11196063426884cf0b1a15fc2c9849300f6438488a93db004e04d428f8f6d060e107c3aa82c520c2373a2ffc0f70bfd3db62c6857f0a4117fe2ea818d074a1f3c1e583ef07e23eb42b286110e361bdc37786e90bfe133424084010b26124c20b911504824eda2ffc6ef0dee232c2ea818d07fe12f42ff8f6d0eaa144c2858e2d071a073c18345ff919617fc96582c702a245cc6e74611a3a2451c26884cf0b1a15fc248849308de10c423491190e5a04d43084fad8baa0f2c46583f107de1f3c1d28fad09a23b64248872115d53eb638d86e9090e12140338417085a3db43aa8b8b1c5a46f48b980231b9d3db616391cf058a373a76cc5d5031a474439689c909a2133c342846b0b1a15fc2c984910a3a3abe88a940a898b43444544303a12a3c2c7d68465021229ba0a8d0d904220f440a888ca83730b247164129842a358c6e040fd80b6238a07bc5d903721c5c37b86ef0dd21c7c26280f71db20fbc5c281e7168a0b248ef81c481ef06e438b871f098a0eb47bd84c9098e130438d87cb0bb203dc07e81bf07960fbc75783db036641dc09492471eda16b489a9381083a0c0a7b6c1b301ee0eb47bd831704e207948b083031eda514c2b54feba6be1ed452a83bb14b13dee0e7944c8d870eb4137926d04e517f62db87a8898b0fbc0dc871f0dd21bbc37b871b0e2e028426083a507c6131476c85fd028a44d420d86c29db31d743aa8b44898b0e9426380f701fa06fc2628eaf07b641dc7ce4eaf890a1204288850f07fa10649a3830a8d8741745a2441389020ff42098618898b13042d69135083a47d497242f789aa0bdc7158d43044237e20dcc1b907de176426286c3056e03fc1e481c522be08dc1538e25075a062c099825f109a4174757826b281a0c1c30488a49d5f1cb413786611ef64ed4637c3ff15f91b0e2ec81b9038a13143e583e3056e0fbc36187210d8e06e4979825f237647743aa801b00e601dc03a91a3112a41dc337877f051615947ce46c3898a0adc1d681b907de1cb4a3080771fe62bf43618e7920851b0e2ec82b7075a5184039801b25e600340e283e3056e0eb40c5825f0d86465c91b4afd8b12164c26546c382664e9c12f8ff523be096416493b50d06108429185250b0a3faa35fc59d0b362fb22fed43504be410a262c1b907de17642fe8afd098a071235ac24523e913161f8872d04be13143ad86c32869131612f83af01f203fc1f8872d0d42015c1f1915f18de3abc24586bf0d6a47ac477848b082212049e783ff098a4e4c919878f0a153abe9b191db114a0912637c25f0b6204cc1d790e9177a0be4a18851f207e100c2c284f9004e23bc9e64bbda0b6519257ec5d90bfa06e40e283f10e5a04cc2d8825f24c212bc8ee848b00ee20d424085850b9a15ac28f45fd87e206e41f787210bfa122c2d692e5226a4e0404d841d082247d40998afd01fe4d1c7e34afd906a47742e68073247e4aec76c45fd8bb21c841f183a507e206e41f785fd277607148af813304be4e9ca1a91db0eaa004c122861907125062452c389058a44a22fec5d90372498412f81c4858f003c163812d218d097e1d78eae837317f42ec83f104be06cc0dc80fd020217540c683ef20321cb4a159077114a122c36386b509963d1c1d281bf20ba2bf42b58437132e4e4a57ec6c7091646542179052914b06e40d983ef01fa040412f83f1285641dca078a788e4b073c0e987248bfb0fc42ea901904be06cc0dc80fd01ee04041f787cb0e5a50ac2fe9077091616b436386c30d6a2bac1d281bf248e22949a391f5218e31bc28d84b2914b2bf444f8749177917f62ea901904be06cc0dc80fd02020fbca1590771f3a121c20c89970605097e0d985d507de1c9c3909019114a097c8048feb037e0e942ea9019036603dc0c6846f0bfa132c18b858d0b2609c49ad81e5283d3fae7f5923ea013180c83d93a69fd71a349a48fa18cbe49022fec5d5203203f407b8101031a11bc34186850bfa43ac9a348a58baa4eba12fc721037e0e942ea90190e4e03dc1f7825f062e09c40e781e50605))) (q (ReplayFast.packedGroup 6 0x392a721ce4b1c8636b4388930e9f4700c47d14bbd8f221e3c1ff8bbca4db1444926525b8e1e38ca8e8c5430f1e1e34335877a9b271e3c3c68d929c0b1e3c3c694769b8b11149a14d938cd214fc3bd4cf7a38a33dc30f8e3699ef11948e8867a8fef1e3c3c58cf6816302c48e2805b1c46364c3fb8e369b27187c3168e3b0cc6381471947f78a36143c6d481731c4d02c68e2805b117a469c0588e330cca231c71140b190c2364c45e91a70c860ff4326805b259a0c4c3fb82790f22164c1c985890b02073c45d8dc5243e050c71d80b12352388a92bc7f3234e49f487e4cf785fa33da8f7c78f0f1a1dec3be8529062647ba926c1771d1d48ee0b88db2a46f1e346598ced19ba1da4760522b838205728f7d2b121f9397e3c8878f07fe397a75dc04904c2476a6dcc45300ba48aa469c02b005a35ba385ce0b01823a4c02d846711c510168e2864307fa1e442c983930b1216040e791a90cca101475d870b018110168e28665080a48dc7558e0f0c3a016c469846723de14440b88db8a46f1c2c0bb8e930a2205c46db523380564c72343c7910f1a1c1c13c8686894b129420552019c1e1c7c70951ef9cf6398474b8665238947ae0b58dcca3bf114c22f8e5c888f39dc2238d68a3ab1e3c3c69450a3a31c3c71191cf8cca38ca8e2c7910f1e073c1fe86430c31470673e8e65088e355a737c6210c3e39ba829c3ab20a546ee8dd8ad70d5e2b028ddc6ab0d522b1233ec64d0cf9080632682008df71e3437d4eb7879e3ada8cbc13f23220d74261516589164592395c2fd0e553bf6a1b821d042e3bf28b3d167217a11548675167889211048615145862622d48fb511984c2236a87ec659238143ae27384d914e143a62d3851ca1c307641b0902ca18f16342bf851ca11704dc2914ab5a1162ad426b8ac0a117139426f8cd0a0f7138c2748ab2a0b704fc1de8ef8a0a71f443d250278b4e158c87e5021a71e1b443c892bca01337bc92d8d48872f0af41cb4d7985921bf46bc50058b3e292a7fac5d9265a1952583c3ab0f9e460a364c6c90eae1ea22f6c0750bd9107e20f84ce90b72c1c42d45ff878634f2175c18b05d616042ff43b98b460ee22f4c59d238900e601c85e89fd70e6c9c54fad871e015c350837d04e530568af8c148a77173429d4fa98b8a4dda7d3c39924751ffe03987fe9d5f01ec9b04e79831e4512718c135060d373e31994169ae735cc4dc8fa7130535ce26283c507862582262c5bd098a176a5c5c5411e012bae79084571e6527262ad8c3884230e843cc420f8b3a167c4aa40f7873e066a071c5bd0b7e2d9a033c3f11392083c37486ef0dee1c6c38b806701c603dc3e587cf0422122c47793f31cf204cc287841b15630fbc4c4c1ef061908461f783af0316155c1f18211058a097c09991df1f8e399c3aa8f7b1c6218641ca840107fe1afe2c484cc84231b7410893171311084636e90d920ee1afc10849c981c6410a4c8c511226926263928a630bb622a487c88f51fd64644558421196c616fc2ed88a911ea4d7c10893ca8f2b039c7d347258b7a16fc533463fa23e228a308c07923dd11be4068a7301520eb413983891b490c0e07392d08423039c5e3420f81c617641f187cf038a0ebc996806707de083c07b84cf0e5a06e41ff911504be04cc2a98989060e1d2431c875507120b14155821520ee08447d6856a84231a841ff85570f9610bc2b288952726184435f85b90bb622ac87d879517ae2d94604814917ed083e03380f7264611bc32f83ff01c617641f781b90a32459c2b581c5265a38a432a83af02660f8c24893a71d5e373a0dcc5890b2613420a8c5cd0a99019e57582b702a2038c07b85d90e4a1bdc3778067038a0fbc1f1830321de08441078079058a0d447d48b8b23bd019e57587250e2e05441f780e30bb2019c24381c50dd21bbc31f8133037118fe1d68f7b0c7e502a392c15115d60fbc1f180f7099e1cb46b9918b21de1a8483b80570e4a3e7426783ff075a272424388950592417412d83070a364802392c3ad003e073c0ea872524d60c1a0a8caeb075a038c07b85d90e4e1c6c39084cf22ce3dec1ff865f07de0f8c7fa8991038a062c0cf8150932309c40f3868c82a30eb49d381a713220544718905c9feb17640718aeb01ee1c6c8b384cf07fe197c1f183ef0e4e0eb43908f7b08621a149d9899102a241740e28239285a38c499792329f5b17348304f0180f610f2763c0150016034a5dec66d0c3105460ea815095d70fbc07180f70bb22bac1d286f70e361c5c0e2932d07c616c4099825f204241747638bbd09164e049f9841b1c5a073c0ea8306977b2ef49ff91d709ea4bd2763c067090e104420c841701ae007c7164bbd8a42147c3ae804b08412bae57580e30bb2071412f81330b620fc407b85190a3e0be439680f7099e2bac07185d9038a04cc1f7865f274e1a32575c0e30bb21f3c0e2825f02660ebc1f1932d07e20fbc07b89c9099e10b42188fad0e5a2ef4575809d27061e441ca82c5042a3c047634fad87fe04cc1d78721274e11aca188fc7222a05425c2c55f19d9107e714843c82a30e2416490048253453c2a540e381ee1764094841f0e2e1c7c0a880e307de0eb47bd85d50796232c0df856b0a82480c2668ff50802124c80440e382a2107c38f871b0e2e04a42ea818d01ee0fbc0df80e3099a) (q (ReplayFast.packedGroup 6 0x73c95e80010c6e196c30c8013209a018c0758707099a0f6c14b81011c5e0e1c3c6849f140220c44b540eb8e3a1c6c72040638f221e2c38a86d0800307bc075849f0942000474f85531b05000621392bd03de03ac24f84a10d0e00044df84230bea164c2c4840f0e3e1a8c74f8d871c1609847318ebb043e48143208d9d1c9e0bec43e80628d0f26fc21185930b120c8c74f8d87118e2632075d2bd03de26fc07588831c560c8c74f86270bea0a5470386871d7621c46c1488381d626fc21185f5110633442408043115e1a1a441d2bd01d6109c14a89bf0646000421185930b121c4470582211ab63d942664427931a4af2075d2bd137e109c4c58553081e360c07588831ad9262e95e898b0e3e38ac95e898b0e3e263621185930b121334441c3db1bf2000411088829317109c95e8001137e108c2c985890e661a8c4c580eb131a3aec6bb82211eca34ba4c6cd8f1ada088498e8d3281d7108c2c9858901d5262e21185930b12360c463c04904c2476c26644278e124af40f784230bea164c2c488c70d46109c74f8e070c4e21c643884a4884f07bc2fa8426918f07bc38492bd0bea1c5c75384278c96109a441cf651a850c8e3c8878b25fd07be4df84230f221e2c1918e650c6e07bc9798e6883df0c8c73284230f22164c2c4878d03de1c243868e6d1c3e1d9632d86bf8e0e0a5c26641efa57a1a841918e650c6e26fc3c883910f1e0dfc0e7865b0c32004c0f786bf1afe09cc251871d13e91afe1918e650c6e398c70f4687884614362c986be864726fc2fa864b0646365c0318883118a387c2078abd1cd1103e3c8878b0c7a098c36c43238002108c7b28d4b044237fc1ed8afc800326fc2fa8001064636bc873840f1cca192c737850d1afe154c73487110cf622f48d380632442365a031c063118d1436000840f1cca0c8c6d7804d137e108c70f81831cd2128c3888be91cee1c7c57e440f800226fc3c8878b0c6e1a1c73492d10da10c8e00089bf0f221e2c1918e690c7a1b4495e87171ced0c8e0918001137e17d43c8878f0f161e340e786a10d0e3994325861d0e2219ec45e832313162f8c5ed8bdf0d5e128c5da8d7f04c21cb4207921b237a39c42868dfe881f16042c7840e864700043438e650c9617d4211847d09020c8c2fd87651ce226348f78dfe931b048c97491d11c86059c6e4476580021a1c732861d0c9617d4388867b117a26fc21185930b121e2c3c6850d257a37fc351c3db09990c8e34380011cca187432585f50e2219ec45e89bf0f221e3c3c5878d064639c495e850d1bfe26648de450da34e22d41fb81c923ee43f43b287690fb230243518bee864700043438e650c3a1e443c781cf0646186433586631bfe1434736432388461a1c23e80011cca1c4435089bf0f1e26344ca84a31afe398c39983230e591a1e2fa81cf0c6e1a1c21187910f1e262c30c8d6f8cb62bf2343c637000217d43c8878f039e4b446b7870d1cda387c32d82950d0e37fa968c4231cee380e38d8afc9adf300c34189990c3100064df932f0002048ca188001024626fc2fa85810b1e14943208d6f0b12164c21184cb039e16243c785930f2217d4211864125a21fdc26683db070e1e341c68e0317ea301c3b08769069e2f52968c5650ac6262c5ed8bdd0c3213745ef86ef0995498e8de8afc9c0719043c8878b1c061b641318e3b0f1a4cec7154e038f1a3a7c99d80c09adf1e443c5864b261e1c243688eb507e238ba000c9bf000212845f540019ade26fc99792d10bea498c2a98d830c96000470152639d3e192c93152d1809a4cbc31b92d10aa6398c717532f893e2faa98ec26102c1129601b84a4a5e71b4438a8afca5a3361c0c18d7a9c07380c6c152bd88462bf26b7cd6f252b26fc5f54d6f893e12846db85531add498e0008e02a437469c3c8878f1316186433591c31bfd37163c7878d0cd60cf43be487d90fa44dc6e251df9c0e1d841c3838d1c960d3c10e831917a50a563c8878d052a4a72885c2211c25371675f8e771b8a36f273dc04d2529398672782291ab521ee43d8d538b1e160428e48d7843a498a43dd0e7286117d621f887b11ae45842fa844d0882352a2fac87b087e235c8b085f51a9e116472e49bf8b2616044df48d78b26160446b89bf8966154c25848d791ae21ec2fa85111aa6353c2318e7a91af235c31b843f06fe0e34347868d0cb639842a9910b137e09848ef872f24360fbc185521b90f617d42878e231aa711342248d52a3bf235c21f868f1cc2154c2c98581096139862c985811cc2236c2594e618b26160436384b691af235c43d85f51ac3355c2268e7c91af17d443d91ac888b477c6a784451a9523562fb91608ceb19d422a84411cf519d672e84491cc117d621f8675243617d233ad2bd256210fc2328e6522c217dc339d2b11c5517de2c98581176e446425b45f5a57a4ac421f8d571a96236c8b085f50cea18743398d5b0d8e300a2fad2bd1a9647143328d5d087e458424a85eb05a6236c12192b11aae23542fa85f708c21c3c6a9850f1ac21d3c46b88c90d624b2a46ac1cf257a352c3218bbd1a7e47143328d5d0b120ffc2c087910b260e4c8d48d652562355c0e491c50c8a17ac16984611aa6143c6b087370e9e23543ec86932597356c5db8d42a57b115c95884591aae10fc90d52b1839e18dc72f527da3d6) (ReplayFast.packedGroup 6 0x42f5867105ee01748e286630846018c2fa802d1c5e154c6bd810b273602c2016c6710002190c2fa802d01d6154c0608db711c639ec72740eb8002190c2fa802b11a639ec07e406380c603ac6a18201084d03ae00091c5081e000446a85890b0203ac2b488a681d700042fb80eb0f161e343ea83ed1a2e2b540e4c4df19fd03ae00082b711b501fe10f928480c71a8400091c500fe018c07581c911aa1a0c17d40fd9b0635dc6c480fd1af9072600091c503924ac4332872c839300048e28d6f0002190c1fe878f039e38b439640eb80c601fc3508001238a0cf40758673039235bc24281ee83931c34715865b1c6503ae031807f0002471446a81b908161c3407584850cca0722075c65b01d5102e03180010372235419e91c50c860ff40e7840b081f4ac46b7440b80fe1e442c983930b1216042428bbd2352477c752433d80c601fc3508001238a19c438881ef05f710bc24241ef8002190c2fa85930b02163c8b088d517be12dc7d8872b1cf64aca0dcc0010c8601442c0858f0fad018e00091c50f161e3403184750372199c0f782fb223217dc2b487d507da0cf48858ea687db1c44753433d97d2128c6c642fb800247140dc866700c611a423a86450bd617d417d87110c3a0bdc33d88bd234e388c8e18df885f7000403184751c550bde03f839107260e1c17b8fb083df000403184750d42236c2f5837f071a143c288830b03de44641f7873283df0e441bf82b704e50726388870d1d4106e6000806308d22bf2031c07f0d4200048e285eb0c8617d41c8859307260dfc1c3838d039e458446a89910a1e0c2c03192b10ce62ef4332872d0e220bdc5ef406380020e3403191c50bea0e1c0dc8afd0cce198c1ab923f246d06e657e800100c6471428687031171018e3508001238a236c02883fd0b2616242c081cf00c612dc06480d11322143c81381ef0392198c0dc41c98002018c46d85930b021a8425b80c903de0dfc28785eb071a2644185902701a217dc03f91c507220e4c1c382fb0cba37140e442fb800201441fe8589039e06e60dc924083df00048e285eb08761504a349168839338ac7118df91c660bdc76d41b9a7120712031c56522c1000600081b921de01f43438001256238ac0e7800103722ef4320861b2532018c95882fb00fe26fc2fa87111c3e127c7d19137117e38dc0e48fb1067a38ec324867883932f6c31684871b2638ea0dcc1b91c3e018c2fa82fb00024ac40dc8e2b0e223e8c89b88bf1c1237e20dcc06300024ac417d85f50372399470380310c4e127c02d840b10f21fe40e48089043a392c1f68ea68393000495882fb137e04240858d991d76360a0dcc06305f626fc2fa87910f1a1c4430e81b91bfe088470481ef117a09e445a9295094635fc7318ebb0bf6365c4308e6d0e0e1c7c73b41b980c61c4400082fb0bea3e8c89b88bf1c1206e41148dfd0fee2af43248e111b26354a0dcc5f505f6018c3888fa3226e22fc704849f137e2fa497b86472401018e00092b107fe0bec4df85f50f221e3c0e78063039239a474f80310942361c0dc8eab0cca18643208ead081e382c326822100b638bc75d8d9d021202241aa88c52495103e0e4800103723aac03e91711c5d06e60e48e2f039200042078e0b21de1b740dc440f8392018c73484a11b0e00049588e9f05f600c44df85f5044241946ce8ebb1c5d072603189bf0aa6103c0e484a11af507264df81c880c726fc0318e690393103c70f406380024ac44df87d905f600c403f80012562107c24389bf0bea18848cf9137117e0724031832310e21c2490540638c4207242fa80630cfa382a031c621039200042fa81cf177a1904756862d00c5072600082fb137e17d40e48221081e382c6c9807d22e2030475586490e1e19e220fc00125620bec4df85f50b262f6c0e4840f1d3e088470590ef0cda01f48b88293083d072600092b105f6073c7158e2f044218f45de8df8800326fc00081c91d02103c71141c9800239740e48e7d05f601fc24089bf0bea164c2c4849f1f462f6c89b8221117e380435187e51d05072617d80011cba00c44df85f5039e18dc2528e810c4e127c20588731192072412187651d0614f438488ea8ecb1c3494141c9800239742528e81093e0bec01885f50c4e102c43788b50c6e0fd43c8878f039e1ff482680130c32197433081c91d0e380474288d705fa391229ec7910f1e196c30c89f50e363a2a252c001256226fc19187211d150bee00082fb2562388c17d80012562353c29e82431cba18dc4df85f50f22164c2c4878d039e103c7318e811b02189c24f84a510e6232443d87090e1a1d94741487b8f221e3c9418e830cb61c744fa861885f7000417d8d4f084f010c04585930b121f6a17dc9bf05f6109c6ad840f1a85109e213887a90e30ffc4df87910f1e073c31e840f239e1862213c0710086109a3ecce9f081e38aa17dc20105f51a1e8b881b9852606e2213c47101210bee17d89bf0bea355c6ae8d4b0c3a127c21393591579109e6ab864d0c9234fc6b2807d22e2497c7d88bea85f717d41008d571a96191c6a182fb1a5e32bc89b88bf15790bee36e89bf1d7606e2100c04325f90726322865b0cba19847418e871c021a4c39b81c90fb107be110805b040103ae74b81771ca5018e6c980c0800307bc4df84230f22164c3c785890f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248a3edc5d307fe006c20080212356132a3ecc7d9124613944ef47d989d2138c48a446988d225323ebcab509ba41ea3ddc55b02823be233ec18d0cf91e8e4a9809114551c2e38589368ecb16742cd89fc8e5744cc7f5470f831616d4888470b812225fa379c35f03b20af495046a38b3e166c4a34687a1f20c0a320c7cf1b860edc2db8641034e006c0098513084e022c4f283ff07fa11fa33ec78d280d19ee1da86c50f4514362d9850c8beb10041fe86c70be919d677b867387d63bd2337c7cf0c8b1b149b5464390a60b92320c01300422c1c3e780d70d8a40a231fc3b7034d189e1b18fd88bef0e942fb461b8b5e147a30bc78b031616dc88845f7858a0d8c18544ef858a0d8c1e3834c838f071c2b484ee8beb16d406884b8804b169c012450d88020ff49b84025804a14342e4822f0e36179a012c5c9004a4b0a2f1c09112b100963e8822f0b920ffc20084cd0c12183c3e6870702021b7406f8427038628ac01289591ff224da2efc2b1225914f650088a3135914361ff83fd08fa109c0e189450b92169c2f387d1004a27a2277c9e90122251223ac98301ce26e2228c3c91ca9109e009843f00360234213444fa88a1144233845d2175110e221844f1e45109e2138474894b0ffc2018f9888eb0ffc1fe84751e421104795447587fe0ff42268459217111a6274890688772884274892e886716a49c0422f8b9240620e3c43307fe100420181c70bca17742f084411d123a2c2cb41c787fe0ff421d81c7045d10ee1ff83fd0ce908be1ff83fd045e459a219c3ff08020ff4201843322ce178c2ef8675038e165a219c3fd0bca17742f08e771ce64442213c46307fe0ff421d4091804a10fc00d8013012200942138432887711542248f1e886710fc304860107fe10cc22084570d1a3cb2219c43f0c1218041ff83fd1e3e112c3468f22884f009421f86090c020ffc1fe8459089a119434690ba866b0cd477744238c7e36d220fc1cb039a1f82207c08b08fd102e16283631b490ca615e8328804b279401282fd06ab15a450d42fd804a155c2d2835507da22ac17e4355804a169420588ab06a9102e1fe880d21f629cc89380a90d4212ec4fc440589d224621aac55705fb1594100c4050bb5009610083fd03261e4c30080250026184c17e891f00de1d7c845422f8bbe178c888420187fa08041aa822e84030ff41ff847f0b7216fc2de84050402102c30b83ff004a004c20080211ea21332205d39107fe51640aa8982840316e420285bf04020ffc9c88401121606cc266420189be13a410089f4880b16f42dd85b907fe100450984cb0de62814274891c845f08bc2d285db067b156c505422f845e0cf21f6c3a3101a43ec9f48a72867b08044fc84dd0802512c51886f3143d08be1fe833d11f208ba1c9c90b09be25aa117c4010806481c117944a86ab22ac19ec80d21f63a447774335a23e449a17ec3fd0806169c17e851f06471d2409192c085fb0ff420190e885f71e3432a42f78d4209fe05488e6840310041fe84030b5a147489a84b30e921a84054879683df156c4ed410f995e115c08741b9866a4b9a07ec6950d320aaa075c6230cf502c623f868c80ff0e84354859d0f35018e34a8ff10da101462d59052805b01bc53a402b812635a2000c00100a2164c2c4802b005a11dc13f8090805b00048e2802d0cd2198c57e402d800247142fa85890b1e02c40168bf517c210cc2a5402d800200b40dc802b238a018c03f88d508da2bf203fc07f0cda2bf203fcdf9043e386a031c1b9005a018c00091c50bea199433380eb176e01fc71340eb9c16087c72740b180c600048e281ef01fa19940588bb701d503f607e806300023aac5db8e328163199405841ef8002018c7498bb71c4d03f607e8201005503f636e8afc81d73a0429580c08163388c71d852b1c4d01fe7118e1b1bf201fc71d402d80560004016847900c63a7c5db8e2a805b0004015820100a2164c2c487db012100ae0318001005600b405892b10ce62edc74f40b181620002016c0010056018c01680b19d022edc711402d8162000401688d508d206e2016c1cf0002190c5de8df900024714332925b0bd603ac0e78643177a19c417b82fb0b120ff42c087910b260e4c8d480b105fa00ac03186450bea016c016808906aa231467b40eb8002018c96540b18162350c058802b00024714075866d1c4503ae058802b01d619cc71140eb816200ac7118001238a190c1fe85f50f22164c1c985890b02073c8d4866524b6386c6fc805b11c638ea058c02b00c6000432183fd0f22164c1c985890b02073c46a8bb71d02356c72792b1177a46a42348e9f080a1c2a015c063000247140159119176e356c6c383eb1c9e02c475593731cc2087474f86611c1502c67278d5b070e0e3432d86670cc63a7c705834f018208a4a0a402b88461e4400083fd0f1e190c9318d4305f600ac38480630bea38bc19184951bf21c243c5878d1c823d4c2ec87d48057018c00091c50bea00ac05882fb1c5e38ac6fc85530cb635ec71993730f76470c921887f1b5222340b984ef1c4e125423a91608163108c6b78d56805702c46a18671084600048e2866f00c617ac2fa878d00ba0bdc07580fd05f6022401581ee85f7018c08581ef9c5e154c6bd40fd8fe6451492b40eb80c6382c707855326e635da058cd431bf2) (ReplayFast.packedGroup 6 0x37cc2648e8b253239640008df31ad2088ca0a8e128993188c111802f08a647ec659835d1f2d0c6e72c80931ad20c6c0bb8e9a8637141c18d91d51d810c6e0098e590a1a141c04980010f221e3c1bf838d09920c246458c8913820c6418d8e131baa19845c586191d1618d422345078a0e151c745866d012635a472c816b02ee37545c58e9a8a8f004c28381d10f221e3c2f08ea70cc2151c30c45e1800237cc31180931ad2114c72c8223005e15de8fd817702e222fc74d8dbd22b64a3c2898ebe8a0f0c4c72c80011be6024c6b48223005e0e1c3c6838d1c260d3c1a692b51d1647dc41b915b251e05dc75f8e9b0a0e150c0f0933b0c463a9a2a3ce59000237cc0498d6904460dfc1c686330c6a3f8475f844705be2f2229ec16b1ba91326000878f06fe1e2c1c684c88a1b00046f9878f0f160b4c16f8e151d7d13262648e148a0f00046f982df05ba3afc2898dbc89970e1c1c68761069e4692252c013000237cc3c8878f1c82024c6b4822704323a9c709927b03a219845558d9f0c3218d473b8eb50b261604258810908b2127c559443389ea158c28e44278a0e450a207c78b0f9e37d41ca4405821e09ba201c013079e08dc162881d259206447d68245004e468c6a34401879a4d9a1ffc1d9049d083e009863d00b1043e009862b000d0256007920c804b18840874013841e0254012801310a60712107c0951436083c2024025841e025450d802507fe4b5420242a3878e0a8a1fec36322e50e4e2de8dfa867b0f3443742819f660a04850432187920ac4891420f87261e8ca1c8a310026025450d8393037e083c2fa943910e60cf445488f521f20ff411b83c9056e0c844bc43fd804a183c304860107fe184c5a284ce867b009420085db067a512c30b420f8026025450d87650bea083a1c9d10500250d563e4918685470d8c7b14253878a3522100c59d042107be1f883ef206a3c34111908c818745f41aa821728b9024607393a28043061c3c483c50aed006e1e687be802726a41c9802507fe0ff4466802507fe3fcc1fe83930d021a8426780df0802132c2e992d50026512c01080951436287c583801b0aae02444bf859d0742030c10040918aae02445078a130b3a49e2048c1410aae094c2ce8a2a80431c242198013802602543ec8a1a802702441c9802507fe004c1fe802101a62332048c393081e1c3c2dc840107fa4fcc3508091084e155c58380951436139448682a3125d024604a8a1b28720e4c583840f08020ff44d089ed13d216f42ce83a1012225149f9870f0d421e6c478886b0b3a0ffc20185db0aae07bc252854702a10e4e04a8a1b0c2e0ffc01284cf01be100426585d50ba616e42868557012a286c20283930bc219043b2853c8bc302540e2453d86d2176c1e288ab146e43ec29e450d87fa0ffc3f9847e881f0094637401b87fe006c1fe928908fd0a8e2ce83a105431fac3cd422f8722220a0e3c44b08ca3c7a04ac22f004b025450d81c305420a8c04a8a1b0a1a071c0124355a0e2086c84642a3925202544fc84db13ca286c1aa8024812b1b742f0809505420a8c48c86f7121e0f0c2cd84c50c2e0ffc00d801307fa155c207409589be0a8c2f082a10dee26bc36e85bd07861ed447f882920ae0e4c0df86dd0bc216f426f82a305421bdc4d783c30f6a23fc41488f9101a185c1ff801307fa008435180d5128e02449bf85e3098a415c4d283ab0f9e155c1c982b70d8a09c433d847f079602541f94617a8c6137c27289d68bc724bc26f89fc8bc30a84a1c8a308993144c1834475874a189a234c1d91ea90a8e20083fd226a0a8c15087150d8e1a8428694390dba0ffc1fe8469146e24cc2ce84e513da11f437b855708ea35ca234c2a108d223fc41484c912fe24bc82b86f71369132623488ff105223e487d82a10b3a1e6c1d0895f121a415c37b899c88d316f415086dd26be1ed41e186f712c110ee3db935e85470a8428686a10d8e0a8c0df82a128721b744ac8955127616f42ce83a10dee1e6c49f88e907864342151c2a10e2a1b1c2868091054250e451b89ab0b7a0ffc1fe82a313d211f42ab937d125d0a8e272892e85430a8426482a30b6619f43ed42a38546286c21d84c90546286c150878d0bc2175c23445e18fb60a82264c2a310f911a638784688867182430083ff0036004c1fe887a85fb1f2441e42a3854221843ed85e10cf90a86307860908020ffc15082a3099a10cc2e68a050e0e1fdc4b98a25078a1b74a53935e85472314307860108020ff426487e127e6185c36942a18c12183c38387f7086625cc51288c505fa0a8c150829710610bf6429894d07fe10041fe88f7099a12c42e486cf1436288417e87d888672314304860f0e0e1fdc30083ff0802231c2e485a90866133435082a305420a5c02b91110f161b4c429870b1062178a463c92909d2286a462c86110fa15a446388c51251231e4ef89d709c22452462c4db09ce27d2441c00104dd21f62028a1a90f71a247fb4445888a47022f1c5e3146d21ce2de85bf130521c6000839106fe0ac4137486f87561f241f9443b812210ea430c6090c020ffc1fe88610d1211f2430c42713c9214e20083fd0b6a034425947f787fe10042ea810109991fce00d801301151f9615884508fc3183c300840107fa4fb425984bb0b661b4a202c7e109ba10123f0c9f509be)) (q (ReplayFast.packedGroup 6 0x20541dc432d874a0e34000830706121e441c885930f1e16041e487b7033e0c6c06c82ab054a111419694328f6f0e943c5878d07920fcc3ea83a5071a00041838135074a0e340008307025a0f241d283f307221ef412f81c50f7e1c5c01a87b68f7f0aac8af850c8f7b0e941c6800126651ede00087910f1e111424b871b018626123d6c31b0952111415240d580020e44117826d0e2e12a200ac015001603523d3c5cd085a480a3d1d3d504a11e16382918a8ef7156c2ed476581a24c0a39bcfa710451c7e31587c08e1f1dcc3b680ea8e17156c6ba46fd8b7e0c0a282c5b30d921e2c0c685d522ca13dc24584d124061bf431385050f511bf624584d12406189c89a4151885a0542107c237054a444c107826c8df708dc06280f926991bae2e587cd079a1f020ffc52103fe147235fc5cf0f791a8e35082a08987130c0d74691901a43ec777910f0f3119f621684cc84d31bfc37c80ea84b7096c13483948c9319743a180ea8c83004400c808a8c5b475c90340138136011c009440d91b6103425d462b8cc644e434a81148c4f1a5433280ea8c470434878819a8c2f171430b4619902a23a4539912701521a846f34617878a43e447a93c90f6a037c36e8de8863342b486d8319210103be3c087e70ef5004e00980ee8c27004c6bc460f80263ada304c013268d180600990548beb004c84745e3802636aa0a5c0130295178600988ce8aef004c37e454780261fba2a0c01320c114f60098e2c8a63004c9cb452f80264b12293c013242d143600991f08a0f004c37d44f380264672265c0130d2113260098e9c8953004c60a44a5802618aa02cc01300b10cb6009832c893b004c44a449780261baa22fc0132711116e00993928257004c095445380261ffa223c0132399111600991bc870f004c8c7435180261e9a08ac0130fb903ae0098618804f004c01340698faa00a2017c65900d212a470e80ea80570454017802b07e2024c2328d42854316742de82a08637011c95441158056045401783f10ce2024c7d88be085c707140d98554851b0a341a8820c85c3045c963422391e243cc7f540658002088c0328de084470004112821f1bb10196112821b1bf900be01783f1005500be017811500561e3c3c5809300ca38540008e1b1bba0b846a18223179211642268e1f24d2388a032c37f071a3f841718e5f00c90b8e305868c85c3000470d8ddd05be38da0f0c00103c237846f882e11b4507866dd82df05c636b201ac0011bba35ec1248e2e805f38ac0008deb022a392c0498d57044600bc01a8e0700b60c6c0f083871d4a471c41b915b251e3a8c23184591d1e143c73243879c964ad48f5431b822a024c01a8e070002392c6f58d5704460e1c1c684cb1d4a0c6c95a8dcd069a2f3a18dc1151c9600ac04980351c0e00046f58d570446132c75287910b2616243c68afd0e3e198c35f40359aae49f46ab80351b8215049268e4a806b392c6ab80351c9649b491d8e4a806b355c73e805d000237ac1118e65088a18bc0b88db3006a3fec6c14035800237ac1118035236e48ca101c07125d507868d68d6083bf00046fc8ddd0432350a08ac3ef00550196701868e805712945f0802b1d4e0194745831b0b12163c08a865d23aa078419f81df0a9904565f0802b1d4e019474585890b1e04542a5855504064b8c2268d6883bf077c1014115822a2fd2101c311088d04560158ea70a52078408a8ec083c31e3c3c6865d0ef504560158ea700ca3a2c5f0852b1d362bf4220865b03be39da015c0651d16024c6b48453000237cc01586231b7247ea015c0011be6089c0154065894a078474d811500ca3a9c32f81de80cb04540328465268a35a2032c1e11d3604540328ec1000237cc28785111d7e36f431691630071045672080931ad2080c73b81e11d3601947608d2b0f221e143c5878d08b636345f18be508be2f6c24e849f092e3ad413293630db21b5c4008bb5171618e438c8ea71146375475f8ebd11e21cdc31687ad10ca22f408a853109e5117e10180931ad2116c6c680011be639dc317803d00ca3b043c885930b021e2c24a84b11bbe099440091371d4e22fc32490590c5a1c248ff8ebe88b739dc2c985810152042c25084b31565080e73b82031d4e117c01542039cee080c22c8d688407197c2c0858f00e2149c90e852483c3078473b820308ba00aa101c01300ca3b040f082031d4e197c3c8878f08b6278430c445b8aae16042c786330a39080e0008df31cee192422d87f52335078603282030cda197c753850703c2119c9808d6883c30194101866d0cbe141c03d8e1303c213246b445079d82384c2ab8589070e0e342c78dd50a9e0d5c29742038aae019476080011be616242c792691d4e188c101886d117a22d42838dd50a9e487c6e08e128a0f01949348203063601ec2648d6903c245ec70941e1800237cc7608ea70c4621b445f915b005e078416988bd116a192402d8173259a36f4189804f0db606fc8a444c980f64a92101d26908c23a9a032cd930cd2019475392690b02163c90e851c80cb364c74d8461256a375418d84c91ad24ba47098065000237cc10d862304060c4c70244c9a56a37546c9816d1d350c6e72c80931ad20c6c75384c90a0e3a2c95a853c8a0f00046f98623044600bc229857689933b0418d8ea70a0e024c6b48e590002) (q (ReplayFast.packedGroup 6 0x23d49f187f3a362369a1f2c1d1039e0f92094d29902511f7e1589270868f0d1c1a0839480bf017c04b87de82430b2c09047ef89ee45923f5c57d085a4d3c47b88bb0a991f8615991128bfb0edc2fe43438c6618c43d0426784ce09641a147dd801e002c0af45178a2e3faa3edc3d3134517861e785e084b7000412d439786ba0e5a324c001288117be00085ee894b169c25240358b4e00d213bc7c704ed07560ea86488d930e9c68d43fd878e0ff2219c5a708650b8602382e0899716cc364437f8706132a117c37f045d1f660e88bbc8f7b1aec74a47758002377218ac3bb062915c63c593b883770f3c0dd436d86da15c21e8c3d10ee917868af85e08a8317342a047b787ae43da17fc18b05fd1eb61d08e348f2f18c46e74773877a2142298c3d30a61132e1c884ca8ebf10448a147538b9e1c3c3e0471f8b9e1b461d583cd06a91a7e34f8641160e13a460146c389ca13a45ef469f8b362faa0a8c4f50aca05421aac7c90e3e0d5234ad20905bd19062ce8c048c7f08dc73f462d8f164c2a222c445003d1856033806e8c270e6c41c46018ace38822c4c42d0c59160604591808af7172c3e14517901a22ac38545078b7e4642279d3c920c64d7a258cf37202e05947f344a58b8e22da227c59d0bb5110e05c819485bf00ac32a415985b24c42011c5b70c7d007e00f83c705be0f241e58019004605640e8899712ea26c40fb813f20050b7e00f83c71399092636e828083bf13fc25640358ad24a7a00fc2df0492269c4928011003e077c06980350d4223744a741df849200ac16f81df0f1a06fc50b859d145a25d41e287bb2412281a16fc2490f16289a0efc1df049200ac30186150f161d7c2c0858f0ad2110c29041df84920dfc3c581df094a0b7a0efc44f0c16180c34682490b121e342c781d10c2a0d8c3be89971c7628b44e68769140e264c0ef44a583a219040ef444f84920aac4cb42df933607540e78309060e1d240918133258224e2155c1d1039e38ac6ee821b1bf1092612481d303aa0eac16f4249934e113c1f483a9055612947b881cf049240f2252c011003e034a227c1d303aa0b7e22783948557015c88a82ab05bd11461ad904887cb40b4784821920e10b7e1d483a5120624ac48885a5131e449a155c057222a0ea4008801f01a60e940e881cf0c820f941558f551ed23dac10b8939130e266c16f8796855707440e782ab02163c2477a82171dfd113e0088019003e062c0698006888b074c0ea83a71ef650bc1ca44438022008c0e181368807039c7d5438d8caa122c0159141033e46521bdc76906510d2672c9114861704fc6e343058eee45fa155c985017224e213bc6b304ee1f0c2bd858722720dec34f427786ee0e0c89c857f0d3d0916264917883db1dcc35f412d879e08dc155818b07660e5416582cd041e0314065802681ab02f405d8b0c80fb46ec5438a8b0d4e2a3a016c02d1f5a03541e492c9046e0e941c5824509520fcc096830b060e09dc25293df00fa073c2018d411cce1c148f086dd0316162c2c8818d03da301c8f0818d16c61b742c5859102c6049409c8555069237441828bd686932fdc182c7530aed07b657f8ae115e2058c0a481390aaa2bda016c0d5079208dc1d29115220e07b4016830484d716745a6402d87920e941f9812d03da09ac186823720ba18e406a802d0bb20c5c1a492c90952032c0809042869309ac18686390f3e445496486950e2e2224368850d065b03440e2431785560164152402d83da04b41e483a507e600b418b826b27610c5e9e9802d83da0f2406a9107074a445411b802d060b43d40f380490c2500b60f683c9046e0e9482e80d5222a04b496483f304d60c3431c830501a2032406784af0d76180425484f327be01f402c85070cb6120422880c30a1a00b419685e508850c1609681ed04d60c3431c83050792035488386d10c0a1a54452430583da02a41e48237074a417406a911525920fcc3e787d31c4a125c037918b0952032c06791250d862b4452387490d421e5a0f6c0d5103a0f248838237074a09b40f281ed0c1203e482f42f18d9e1f520f6c3a5046e09b41e480d5209e18f482e91150aee462c03a8320825b08dc06a83a5079204b49118fad072904b606a83c9259208dc1d283f3008e12a409690f503ce145c1e48237025a43d41d280d505e20e5425281ed00fb01dc03e82a483db08dc09690f5074a0f2406a82f1072a12942c183170b2a12c428893df060a07b47bd8403033e0fcc242932d0f9a0d249d58d5108c235521a4c3c9046e4f7c2c5818d065a41dc1a480791a6e41b45c04317879208dc09690f5074a035417883950322067c18b432d865a2d6a096c0d50d42015c40e83c9033e08dc09685fb0d9a48841c682a48887113c76c845508863c7a1c6c015249d07be0f7838d044a4c7a1c6cef5045240b2196cbe517c60494579412d879203543508057220e0e9488a80470c2503561d2838d00020c1c1e48391065a09b40cf8245061208bc31c81230e920fcc01587910f1e1e2c3c685130a3604b425480d5088a1f540e087ad0f6e4b044bd883114651ede49a883112ad1eb607586270cb611f2196c3a5071a0004183812306121d243c883910b261e3c3c5878d07920fcc19681c303821f4c8ff87bd026a146c09691350f5a00d458592c1189a2a3c5b88c31223a) (ReplayFast.packedGroup 6 0xfec1fc886c870f0eac3e487a4870b1e343e1838506ee0e1c2cb8697227109de373827691133acc27a85d7111220ba467c41b083a09a43519146919b10b4245941c835b06b42e148b791ea1eca441c5d1055606f2437c4f50f4e122c8a08013232906b60d689509043208471447b3885a1ed43d986dd0ec221ba34ac3f70d1114e606380cd003d0fde31986310bf90dbe2ad896c860713a4181891a835b0dbc0d6838d8ab628221b7c1ad0aae0dbc4fb84df124d0dbe27a818b07190c0e1fa83f709ba13a448b89130caa10442168e5c835b06b44a883030b861a5445b859d0b7a1e241fd83f9089e3f5c1b78d3d0ec214e40df84e512ce13d444148b78f1222dc0df896c916f16742274695835a282418185c312a21a540df89770316529445b8917241213944ea48b78f12166c227469592a20c0c2e1818b037e25f445b869513f522de2e184df1259226632a848b0f1e00ac7a681d30aca10449bd4895a56e1552441c565240d039601185b701ca17f23afc77711063ac2181c95106061d7c5148a2f12a216dc2bb48938caa27da444c4c70aa9220e25e85548ebf06b4504471f8b6e1f82181c5c3060606fc4bb444f87f60fe40c385bf1fad0c0e2df818707f20fec3c3859d10c622ac22741ad92a2170c18181ac8d471c7c8b24303828216ec1d481bf0a7216c4351825f034e258c091875f12d2166c18185da8ebf16c435184e50ebe259a351c4df12d203444ae888309d213944be897112ce0e84a1c848b1e9a1a8c4c04303915a204c3a9895a835b170c4a881ad07ee0fec2dd85350fda22b42ed859d06060fdc1fd85bb0a6a1fb445685db0b3606fc441c969160e242427489708e3f13e422245818b5e16020d6c3f707f616ec29a88991056061c0d783710e3e16642cd859d035921862e98010835b06bc1e093e3035a28bc06f87e1136627ec2e9914c8fc3174c2c045c3820e286229cc1bf12110c0e0df897c820f1f84083886107f60fdc0e18303142227ac0e089811262170c0a0855d0a6a226441581ad1d1a136c27380df136e27fc51185c9133d0c0e43081c10606259c484943909ce25c2181c6eb0ec21f3408a810710c20fec1818a0d116e05046ac83c1227e26ca181c10710c20c0c4ec891b2872139c50143038dd61d843e685c30f0e061c1fd83f707f2050429c88931132218c41585a506051f86083886113c6282444a87e1038225da433c7d11079041e2b181c310ce171c43088831112168c46684db13ba1f4ca1c85e7038216ac08348cd90ce21844418921118f1f4c252410789b6259c4f389eb19de17141e283a3020d22264448942918b0fac1a7486790ce357c4fb486d9dde169496f48678f9a28bc0e189f70f121f343e883fb07f207044a88a2910da0614433486d90da25da38fc3fb07ee1c7a45fc75b220522de506855d13cd219e30c85a510cd229601592ae912b1574504488989b62412441c4d909c2244a387c419270909fe208870f0e92396c86386a104fe465238fc71f112614d243ec7490f3621ee3508e5a90c307044bb88610b5615a43e8929e90e7061c1fd83f90af220ac0d7486190c200d2437d2672895218651487cd10c221b62e28a2e90c31f3443081c312a121863c38569030e0fec1fc85a50746219c431881511d2208c7778def0f3246443a4812310c24f8c4e385f713a521860b4816502ce0fbc1fa83f7215642942368f1687af1a847a64303920a0c0c49e870507ad041e0c383fb07f215e4415881f0362041c0cd48538d4e449a3f0c5c30fc2226441582528fc30fec1fb81410a691d4e041836103010ebe1d291be84b3097c09983af1f8e0964183474180de2b42187d3d30eb60c3a39fd0b11e7a08748424379846e0de4165826f0fc2012400f43299bde50f4194471f87f20fec431470f8b5a4b0440b812311e241cc99c46d180ee43b2315c5af0aed189e36385de80230f341d585b30021183e2ce92bb0bb5182e3ee91a08c0701344de43818702445a2f1c5c925a50d5631c8697004d004600883548b030044368457780221c7a2b8c0110ea5004e00880128a0b00442824245802209122a3c0110c4d09a600882688a830044387453d802218aa096c011025914c6008860e8a5f004472f44138022104a293c0110e81143600885e2829700440a543d180220f42264c0110aed12760088546892f00442a0445f802214f222dc0110a61114e008852e888b004429343e5802214321efc01109910e1e008857086a3004424e43498022125a155c01108bd074e008845a8257004409541d18022114a0e7c011070d0456008835081d7004408a4027802203aa00fc011004d006639f87a480230aac3058603069207444cb81cf0186160434487210022006400f808b07c9007e4cb834903a6073c1b089c121ea007a155c581132e0d24305801f074e0f7c7bd876b05550f7e2c0834907be11122c0c997069207440088019039e1602428c3c311f9086677d88512106086479c4851844e086c78248378e4e1c8c8144385870a162c3e1481d9dfa41fc82482191e39200610b90848fff42c483f821b20910b7e37b818b0916512c16f434987e20fac1a481d1002200640e7808b1dfa265a1a4c3f107d6395c1a447f79c9229ca3f9c8f521f217143f981ae86930fc41f083e7069115ee09c8e3887af0f5c2bd47f5a1f2)))) (q (q (ReplayFast.packedGroup 6 0xad435080570c620e9c364823723160c8435b866121c6009c3c781b88d3733d456591590176205487c81c128722e6c1d185a518e6039c82b8bf90106188a34bcb4319ea2b2c5cc8d0e8c7f0adca33460f9ede0fc47bc45f7846a1eb22e1c56904fd16e60e180908a33146427c845287af0acc31f432389be33d2048cd091a26024419181bf28722d0c56584e909be139467983d719b50dae208856b1ed903be82e80ee8647344c0488acb064606fc68a859d0b7a13a426f8fed168233cc2ed836b11550c8e0df83231a290f5e2d6841122860bde17b8680864716f426f84e507ae2d0c67a859d0d8e1fdc40688ab0bb60c8c30745798aae09fc95d43d7968633d42de83d7250223749be87490d42155c72d92ba87af0e8c4e48c2309160f5c150455989d2137c679445190fa1e62048cd09012205a456543fb89d23fb218ac1d91de90c1e914821081230244a1c8d148123342404881c515960c1c26f84e909ca33cc3b28cda860f02440e28acb09be3ff467a40918122342208ccc95186a2fc4041811881232b2c048816989d2343a048cacb02d20ad418382b507c20fac1f88acb17360f1418a8091074231cc100815d08a2404218acacb18ea2fdc073808328ad05a60e28acb02d20c541ac8b9b1a2616741fd815d198204fc1ae905b193205d40998fcc87f716742de8c3903c60e8445488e909be183c3cd8cf508221a847ae431595960c1e5cd83c501220c1c68983a1030e1e246398cc120ae039c11a8314860f0d641e38d13074231cc100c3c5030e1e2482b80e7046a30a43b091c881230244607416987f62e6c0b4815d08a245420b4cc391a260e842ce85bd15962fd4041816907de078c78488a911d2024c26f85db04021e6c67a8557060d05a65fa84751e2632647ea816887f731cc1fd815d0af20fbc2ac90068af3402c2accb9b08a304fc66043fb95960f0c048823507f60fbc5cd905701ce209c6148fab109e1d8445c93d105050fee1e3823507861e2456584751c7a2e6c82b80e71046209c6148fb3109e1d8445c828303ea0d5c15d802126220e8464d4091987627240488b6a87f30764228437986a20de21c6cd1923210dde3ad83b1113e11142824371823a0dc218fc7c9063d0dc603c815e86df1b142ea878b031a440c245851528010dae40690fb14e620fc89343238aae09fa183c74910f507b63e6913e835b16dc367910309160344895851b097105a60ec903c820f0c1c2e181ad03da28a4083855702d2156c2af8a1113d613d41b589ff254e0c8c8a0436b82d20c1c1b7893082d305a44bb818d020e155c0d681ed14520e8c3c385c30b3e06141fd83f906e20ddc2bc88650d2e207c478812314e6205c3cd80a90e921a8487f836a86ef041c2ab81ed1452170c0d685bb0abe0ddc4f7827f13b1041e2e181ad0b3e0fec1fc81ed14521e1c0c28fd702d20c1c083898111ae0634498836f13fe195401583038aca09fa083c1ed14520c0c0d68193020e0712181c5c3035a167c1fd83f90f0e06147eb85bb01f60e341818a02889f29cc1fac79b01521ec21c6c371031a0dde3c688928607170c0c685bb09c60c0a1b8c5c306de03ec26e892086df137c2e141ed835a170c2cf818507f60fe40f6882107ea16042dc8fd686d7170c07d891709d227ca0f6c307145e16bc0b485c30b0215dc2eb836e82d306b42e1859f0b7e07b41b58169089e176c3c38371115222ac77c90f9101a04e40a08def232228344e289d10eee0a8a0b4c1ed02d21e1c514416983da06b40c283f907f6170c2cf85bf10ca23c41bb81690e92205c51443778b8616fc0f681230d2e28a20b4c1ad0b86167c2df83f907f606142bc882b03da05a41cd83a3138a17dc8c889d082d3155c29181ad030a0fe41fd85c30b3e16fc43288f103da05a4350912706ee27ec20892b313ce13d42ac8a0c86ef06b40c283f907f6170c2cf85bf10ca23c435091270af2207c0f6837682d306b42e1859f0b7e0fe41fd81850af2207c0cd80a90aae3db443288f103da45d40b4912713f60dde41c892c82d306b42e1859f0b7e0fe41fd81850af2207c0cd84a302d20ef44e585f71fd626ea0b4c1ad0b86167c2df83f907f606142bc881f033205a4439436b83da170c2df8307035a167c0c283fb07f228d43c383a30d2e15e4432844f0246207c47885570336205c3cd80a927d21d2435090ff13fd07b62e185bf060e06b42cf81ed089e176c1b588a9115643e4406819902460ddc6f79191138e274c1c2c75b0bed0dde315838c83db0e3427a85af0aae1b9c41085cf0d364e3c1bb87a50ea215c435f81ed070915c629e85470a950dde2e7837706fa1f0c9c685708d37173c27a85af0f161e8489c875706ee0df42b8869b0f8520861838a2e8dcf0c1c3e48a2e871b1b9c1c685c28dcf28240d685c30b3e113c1b887ba87eb16bc1fa87c9070e39d42878e988bdf155c41043078b8616f40d6859f07f60fe49c388ab0f1206147eb855711f21c2c2af8a0913c61ecc2e181ad0b3e0fec1fc8789030a16f47eb86e7103e37bc4e183a5270e22ac3858a090aae0fd41b383c5077e06644bb89cf024605cc0b48175031a05541b182c509de42d4773900d0bde0c1a46bc5c30b7616f450848d58df215c2469c3ab0a1921b634287328dcf06b42e1859f030a0fec1fc87890b7a15e234bc1ad030a) (q (ReplayFast.packedGroup 6 0x1f922a5c5cd0a96163c3a1828f0efa10dc2a646158fbe038a2f5c0e30aa30ac418287008a2b1e2c28a43338666246a28ac5af207d12b66018c0515f62e645f54413a7fa104a23fc4f50c35029e465814d1106124c05344138d120e4631888488517173c7584267890a11fc31a88ea81c7099c1d385d907e2104c07184ad00d64a246f1828b072209b2256c4ad0826099c21693230aca1452256c0e30826099c2ec84ad0aa21f543c5828b80d60f8c1f783f1074e4cb4944828b1bc613ec23d826d01860e24146455191ee1e3403583ef07e2378c145847b0185038e20980e300d6099c045893d00190a2e03583e307e210b499684fb2512378c14585510e8e09c2071c41307c60fc4133842d0b9a1e9c26791d70dba12b43e587cf26461c5c32085150aae1624465855501c61d842ed88a911ea1ebc26f8bee8b1349547bf91088a2b4e844958588895b1454133441387c60fc4133842d0bb224d4209893b0c2a12b438d944b0b2a24740a884fb836624ca256c3ef07e212042f581ee88270fc4133842d0b9a176449d861509be2fac36388cd045e1ba438d86ef0902104c2f584fb04e24cb4256493b927624d41f183f104ce17643ea878b127a1764996893302a124f60d9815092770f8c13387cb1273159449bc42d0b9a121492893fd24fd24d6133842d0a2a4c8c361c5650909145621685651215099e2e6809307e200ac13387cf0d1e1f5c361848b0d9e440c2d986810a2a0fbc6a04933801a0e9c45d941b00e60ebca3091dd2139099e2ec82670faa24cc498c5d91262424a499c02b031a19548494929a1de0f6c03a91fc924343bc97d924084cf024c13388f70f961a3c1f886c307de41da47bc3db2089109e6b193e51105099e04985d912521f3c3e583f10056068405484df09ca109c133871b1f3e334a133c3ef0b9a350483b81ef21de08348eb892104ce1552213c5cd00563e745e08be317ca109c7cf83c311ee16f436e8ac892531a3c1f785cd07e21f5c3618929240524c67fe81c4925f01b4038906c9243055c0a740278ee2009a47bc80d14e62cc23afc5cd11ee133c26691d70aaa1d7c3bc892091ef10b447b414f9ac607140ee819f029e0482485c5cd099e133493384910cc6472a400c5df121609ba3ffc47d090a011494947e38ffe200410f822520551cfe39f87e31e3a088483f492da51a148a301c60304aa23ea495d1090a9248f2400c80120d521ee43d90108fbf4f643ef4929a1de41da493c2b1046e0e9c84e85de924b378c136408f8bf63792021c23727be023c0219424924706cc0e248ed80563fd210ac8ed04e1083610a936921b208349b693e692434e34383491f84da23f473d4909a7be4a2247ec2730c7a09b23a2d2310e0e23f4484454b8b1e1734903854b00560e522c7c58f0e8a0e5248ec593289600aa48dd341004d246627484df18cd111e0a78447068d152e3a2854b0a9e10e48a5491789d2137c5f446f58b9e1bd2222c0cf08890a2e216828a922b13d42a5807b244d244e27484df1671244620e80cf0975243e03991fc921b3ecc0848f12921701248e948d7a1f223d49e493a526bd041679b81051ee9111622288d70192007a484c23b04e5109e895818b0b6a034424584268ebf173c3af41c989d20722481c3db1205241e82d8a62920b181c1684903858a0d5a47ec6cd0d76009a46bc8d7003d036e3bc877101b51f8e3f1873e91f70004a1f40a782a60aac22380a691e716742cd8d0291c7139426f8cd691af111c99248cf8082008a464c6b90bf9077606281dc913f4adc71c489383ee0c92447d0d926da1002443cac310fb137456a482b82d21d3c41e8322903f176408c81c482d31d3c3e88d0915961d3c3e781688f5b06e435f8349054d15660ec80bd1ea904660e18d090e9e0464583832386462b2a08cc1c30e9e16dc56587ad004621f408c802926d6154c40f84e9186e2fcc415903c823321f43a787ad0046070c56583ef0ab203440b4806f023121f60e18acb07e205a4014482b83b220aa43dc1651fc921ce98180928f5b2b2c0cf81c30f5a3422432c19f075608dc0168db08f5b156498184e909ca336a2acc7ad0ab2341a317c3490e5d00f6a458680805f00f4317802e9057228464b473d882215a423f437186e20a9224ec48b0e7a12720eec0cb003d076e0ed81dd0b852086041836102fd1ae636586b9004d207e0d68558820f1894083432b865623ea3fbc6a126f1041e08392828fdf1e342eb87ef119d17e63e586f48b87170c2fc47e384523c1a3d8d41122b11eb62748cf08f430ac437b872f0f1f1adc398474f85ee344a37fc0931de51b9e312874f11b2185a35fc78f22ed1ac63c787ee8d3701340f846978d62041e464861880bf041c02f4009820e002230cc107110d17e608385f88c2f041c44745c3820e1f8a2dcc0a91bcd0bde2dc82f688b74bc40ad42f78d2e024417b8b432872116a293c4ff22c9116e0e086191736185c68a42f781222d0c34b81c11596170c17b8619006a1a6a17bc0910d2e2b2c5a181c10b8600d404891890df21bfc375869715962d0c0e085c30b9216a45cd878d0916149c22d8d8508360bda293d04702ba149c6e9813f1702139c65f45c38f9a18642e1869b9736185c68884e719bd1a5e67a869701222d0c34d8acb22b2207c47982b50fa61bdc837872e8d6f) (ReplayFast.packedGroup 6 0xe4420b863305c2148a171c04314f10b366b1926f084d0a566f192890826030a134c791116106f62e68eb10ede09a2071cad909ba2b1a065c3c9056208dc71280db06921e3a02cd18b0de20f241588237074e01640a7835106ca21c475c40598d7e41741b2404381c6016436482b1046e0e9c2ec8043019607140d1d12b01a2247a065c7df00b1010e1d3805905620f2402180ff0346032a045c3a7046e029c1e482b1072a06e4045832111fa13220d1c23712122492065c04300b20ac41a280e30bb2032c0a9c2b11c81032e08080ff01f21b241e482b1046e0e9c1ca808b22a902362e686c907920ac411b83a701b60bac9fb826d08a6068c27e85652041022e0e280cb03ba17d41658364808701643f280e30d92462c333917b05620f241d381510086243202cc08d01c601642ec8153037a513c04541bd874e17440df8093037a01ac45789230916233421692891bc6105425982710afa1b342aa81f10cc612d43a241bd81260f2c2e881bd237248620a9c153011a038c02c85d9065a45520a9c0e3011a01641e581530366054445241538ba206f47c1814d02a61112133d193111e1cfc61e881c84771cfc301881c811b023402c88cd0f4e10b42e682b701c6176411d944f115e06fc0678415228612ec2be86bb0d9a07c4383866305c508ee0468059119a10b415b8266811b23b402c408b80b21e9c4764059811a01640458093289e4e7a045c08d01c6022c14a847504762fec166815112610b36071808b052a11d4046823b17f617aa14ac379011a022c1a280e300b20e9c2e6842d0706003445782950e62503c49491fd137a12b4039881d078e0b3214ac0e30116245c0068345074e12b41e383f3052a0542256d36906ca1cfc4de881c87070de402c939e852b01cc198829504b651821bcc08d12621f5a11dc08b04750ca62ce8d2684eb1cc4397863106523e84346408d811a06cc0e480e3074e022c2e8834500b24d74849837908ea0e0c03592891bc64a5c13882750e610e0e04680e3011601641a281c90366424c1bc83cb074e0d14398872f0d060d4482e825d22a90de61d383cb07e642a4166c7310e5e17b4318868306520b341a842758d0611ec239835104ea4e62199c55f18c10ca63b88779066502360df808b01c60234486428f84c62e1a13ac77d1dca408a045c2b70391016602c85d904ea024c035808b001a06fc491815084eb09d41a2805901c6424c194828f098e0de436183c707b63f2c342822f08be13ec3b882cd859a0d5a1bccae50d850a3e849828f00b1099e2b2826686530f349d68938852b46648ee826c84eb016415b80e304ea1a3c5729193051f22ec0a8427587d601641ed82b7098e038c13a809300d6022c6f180450b1e11f213ac059098e1b0c15b87d681b708bc1d38eb907e5023604680da84af3e4c7d7821b1f4908ee071890c83e30f3446a408d802a1734844803f092619f404640a7878e1afa02cc05901c6036c053890c81b73d647d940c581b60d5a053c09324aa0542031c5bf0719016615b80e3074e0314031805904c2099400a928922e247b482083eb1de642dc256405987c2018c15b80c5246208ec1d385d900b2071400085cd031a358c0de80a7072a05340f282d080b30adc06291ed208248c411d83a704ea01640f8406383160adc06291ed208208ec071806304c207c494e829509224cda0f8c2b701c60fac3f1891680c7173415b83a700c609d48f6825f109a07c2031c2b7246247b41d380631b8616dc011851309ea15c2062c5cd0476038c1d385d90f1a0f348c987c1111e1be42a080c504ae079c9ca828f002a4a2415b80e307d60de2147c0e30df217341e687c10a8217641d3823b0f1a031412b81e7269a09d431c85d907d6071418681351105095e64e81c4818b1be407185cd079a1f042a0878d04760e9c0c5839504ae0984062828f07d649ac3ae830c851f098415b80e3232617341e687c10eda223c1b282d112de207448b425784760e9c3c683cd03160e5407182b704be17343e0828f0bd508ee12a823904760e0c1c482b701c60e9c2ec86150652186c12b81c48c37220c1f58e308c2b08348c9929c865308ec15b83290e0e10dc3318383071223142e68255056e038c1b293070b1f0c4448b432987060adc07183290b1e17ae0a887d68623207418887e28b1f17343e09193241e150c49b87d686530e0c07185cd056e06fc0de81390b0217343e0876123264c9c1944379903a12b2194c4e909be24644898cb7191e0eec1944207840e0de408783948a970c143ea420f8b9e1ee42aa414f87920ac41d3918b0fca083c103814e825b0ac43f28207025913061588237074e2002178c6c705e1111e37b844701f2462a1a2c05718b602ce35080b281c717ac07185d90c2a048615883ef005a4cb41e48237074e071437d8121088e1f5431684f50aca054490383450a95111e21685cd07920ac411b83a70dee3fcca25918b064224742c680ff072a0de48a586410e862252090c6fb05620fbc01685cd079208dc1d3802b072a04843ea86f723160c8407f83790b1e4cdc42684bf08a639e43204379859a08241bc4121874e0f2411b802b072a1bec2e685b709ea4cdc42684910c3603fc95b8453098204ac73c83210c82111c0904641a29651b42aa461b8562462c38181cf0bfa2194072454d840e))) (q (ReplayFast.packedGroup 6 0xc3e0218a8c86032b5c4518a8a85eb50e464142ab95b6228c541420d95be228c54841e98aae4e820a6c75d026a07a2046c08d029a137ca35414d811a18ac2cd84d709be010c1718a850b7a176c45488ab101a36d452281bf14b6032c18040eb89ae137467240cb8f1609d424985af031609a421b8439039e032a046c42d075607243e7808d029a155c2d780eb22721e9439180b1289e1212075c5af09ea44e490386b30a7a03ac0a7c6830e61053604684df039210b42e6862b0f16166c88287250bb622a445588f5101a053410683010dba2954529939f28963fcc8fe85ff03161634039889e829b166c31584df011a299c0a78a9c811b072431581bf008603640a68043037e063426f87cf085a17343c5859b055616f42ed88ab101a02341e185ff098a1d8436e82f48557010c06a82aa829b155c0a6430191ea43e42e68fa927c6369c2c6857a85ff29246da8a8a85eb4e7ca258ff30b1a06cc44a42ab8aca3dd20a6c4f5240e05442d783ab0f1606341e5814d02aa1454134849304820aac1ca841905fe0c9c17a851c829f0f040a78ef880130624004408d811a28fa06ac0d5149e02fc54842ff8b5e1c3a17bc59d1a050bae2af8cd283470ecc0d142e391c62aea0e4c1c9110d0b3639086b6852b1594437428187620c3a0f7c3ef03dd0166918805884eb062c99b4267860223ea131c7d30f4109660c687ee84ab1e4c17b42498712096211dc3c7075d081e1df8206845f0d048514227808620aa016c2b1005907be1f881ee841f08bc75c420782860dea0ffc3d50f7d07ce1d5840e81631d443ab80b0814b0294120415389ba137c56a414f82720542088c5bf11f2208c4558da726be4f8c9e485db0ec21b7409c80df0bdd032e09580e48163117c24b405f8222017a046cdb514fd01360f9804d0092008a045c03f119d01668f685468087010c05882b1074e0f241f982370bb201640d187df0389016602180b10bb20ac41d383c907e6023437a80cb265a01649fc80f901fe111c015808a8197010c058808d0bb24cb415883a707920fcc11b86f72252181c0658364811b010c05885d9011a4cb41e483a7046e1afc0a782b107e64f6407c80ff02a6022a046c0430162176499682b1074e0f241f98237040e040407c80ff038a07fc17f93f70bea023401542078162010c89f85cd0bb24cb415883a707920fcc11b918b0fca1c0c0ff905d22f64a6488d924083ff02c402183a705620f248484121846e081a058c0b100861f2c2ec93f9024107c62b29226823f05543bb88888163010c2ec87df01621f2409040b380ae02cc7d640b1808617642a887d4808702c4113811f008651bc56e81f104aa51aa0f8c043023e4414113946f01622b74133872509ea0adc1d385db115223d41068a6315320f141b4823b01be0f1c12481f107e502c608f82b7044e0f2c0ff84750ba2083c2b28151085a22ec9cf87ff099a1bbc38a8685092616240588419110507fe113811f0ba206fc27a946f04c615940a8920702aa22ec3f5939f03fe1bbc7724263823e089ca3780430ba206fc80282b7074e0f2c1f9818d04c6055456e946b15320f0c26286dd04e9098e08f8227056e0e9c85442278086047c88282270f962b74133825504c5099e8028ffd262d098e021811f28d61f2c1138add04c61c942ed88a911ea083436e8a63078a3be41b4813901be23d46d3876125b20f141f790ef0fe5098e113811f0f9644140218adb0b3a08ec130d46b15ba09569048a628477241c5574227844e05540a8811f0ba206fc11383ef1ac6055402187cb15ba4014a35892106a61d842ff8a98844f047c1e5820f0aca054421688bb26461ffa107c043031a00ac32a93f0841b13149af83c314a90756113903c823f047c10683c70bb24cb410783a709ea07c41f982e3047607c410685cd21de49ec97d864903aa155211dd0ef265a0b340e285b104d2185426741f1841a173487792d7067615520eac34702aa506a08fc2e30b9a07542ec932d041e0e9c27a82950aca481c0f89355023e16c4497860c83e313d410785d9265a075402182950aca481c0a883dd067e0d9445d81f1284e0a0454c41f182a2159421685cd074e1f0c17581f1082e1d741c1848283ab17341f583e10bb24cb410783a7065a0b8c13381d50aae13d40a89207023e24bc8dc91091bc6011449687e2823f1cfc08f881c83ab10b42e6932d03aa08ec1888de300d601b49cf91d70ebe509c2aa423ba10242b410f821721ae419c5728de300d6133a0eac42d0b9a4cb439f881d04762b94000826304aa098431b91b5072a0754a2584cf1fe6163444a81a71245099e19685cd041e0e9c3c691930f821f0c13381f112de0de418887e308f24a340a88383a372148a1bcc25503ce1e0a196c20f0d1e024c39f82e2852b00ac32a87d6823f197408f420f8bb20a5427a932d07c60fc410787d50f1616bc134929d0b9a43bc99684cf09f62482107c20d0b9a43bc75886672492083a175c5cf0d1e4ff42b286890c6e0e4431884170c6609bc29192a7047249aa14ac5d9265a0fbc1f880430b9a0a543ea878b0caa0bac1bc90770186024c1968de286f34cb43ea878b07c60fc4347842d02a2159427d890a85d729dc26e8a70852b17341f183ef07e20b8c175907701260a54196c565125d0bae2e6868f27fa1a240a885650f2e) (q (ReplayFast.packedGroup 6 0x90445590fb2086063407583a5058a1c4c14f8197167a01fc5828415084e4d0411c81350eba052c1ef82a2832f1c241d282c506c620346d284b3074a0b140c683d303ca105421393410246065c054875d042a0f7c1f88d3a853f0b141b19327053e50e459c429f874a20346d28d01090612ca075d327011a054c075874e81c7038c25d41298ab616f41df876907da15bc69e40e3825206fc046815301c633d42ad85bd053e15bc2cf83ed16510a7e0a98241115223d46d08cb881c70c8c09480e3065a06fc0a9834102a60f2c0c683ab0f1603ac1b182c50e264f4c3ad86990612096c8a942818b5e1d6c2ba412982a602340948cf502a6156c2de82810ade13cc1f68b8285030da412083af170504a60718129053e156c0a9828109ba054c5c9429f899a04a6071832d02a60c8c205834109260da412088a9115623d4406839303c62dcc14f812888172e4459c859f06d1038e071840b264d038e071840b837e12b2071c08d02a60cb43a78241115223d46d088ab21f620340718b29197632dc5398891224e0e4c0548c1d0d42177c62c40e382a60cb4046874f048222ac40688a911ea038c59e8d011bde12cc1c98c93053e31aa071c153048222ac87d88a911ea038c1c9807f048222ac07583a506c60b14617802d1b4a2c42071c80d1672038c6f783a70816323a256c153065a12b42ce8d0109d24c5a256c153065a12b41b48b9106d2054c2748a5c895b023408c932702a6135c191432d82a6341425681bf095a0cb404681530232156ca4f84df09e62de41cb8b8289e7052465c44df85022e4c26ec14104a620946488beb1586204c41043ed9b42050c1f6432d91e60cb226bc369172513360468118865b0cb425dc1531a090cb62568153011a04641b4832c895b054c1a084ac85871e241e185ff10d21d8c3b382c2896b2aa405c8c1c896730c49ba8ac4895b054c19180eb293e03ac59d8241115622a447a8d051b420e94681840b197103ae12088ab101a03aa191c08d0645124e59f836915c50c76093831c89070e9c31f4413857a104a223c2450dda1432222c6f70bc109062dd877a814303bc05082411cd620ba21cc8ad10262cb414d8afa884f0e9c0f2841986c6101a20ac3a703ca0d8c9a5415389be054a140c2c502660a0412f415382a650e443e44138776104a1d6c5d30b01079e87d880d1fb907963c683ad0e2608e41e982c5031a4d040f381e507be052c7598903105d0b961568a9885870b0c30b41c986e60b920a9c1530391104e1af88928537050c14d41c989be2b720a9c1c902a50fb63b485368393137c04681190b360da40e442ff853e295a0e4c1bf14c5054e1f681530826156c2de859b0bb622ac40684dd09be0bfc525880d0b3636d4a4f81c882a710540a94417a3160c8426082090d71105688283ed8826156c26f85bd0b36176c4558adb07da292a209c08d09be2b2a1d7cf4911510dee1cc836103b20ffc12680a906e60dea1c2d01b07de403a1b4c3c50f750ab61e087ba8557167c82d429b81060d7c0bf40e395824dd4616408d811a038c67f84e90535098644b807e82532da41cf819902460e12046c261011a0b8c094426184c206fc14d80e317264824849429b81c62b0a130c08d01c6410c561934f2125078e5718def16f104a60718d0481d72cec6f78c9081c703ac04680e30ba23644182917f227e04042a1854502520fc415640e3808603ac04681e309ba137c07187d70b7a04049ec81bf273e2ab417f86dd077e4a1a106c3f11f85078e26f80eb011a4d3c9f841c9947a37bc54040eb81d602342e785f9039103ae0f180eb06d1078e13081e309be298a0f1c8a921f216fc8c89043011a0ea426f81e30b6e1f3c9b5913115ba1acc1d741e3811a0ad41e488ab21f622a447a90f900860aac10681e309e6447414d823f07de1cbc39886310db1103e94b93be875f0ad445490f911ea13cc3e7949f11a608241b24391948602f4581426184c2137c39242618b36176c26f8260829f1bc40a7438384160aa21bdd1d900450486000812086f336d462240eb81d61374692436989ba2e92175cb6303b22dba075d20901d50b8e2e785f8853f0d8c01642699b6a02fc93b40cb830a0a7c9ba40a58b5e145413480a4816350e4636408d811a31a4175808d0162032c2cc82f70aee3412065c341158606fc5c9943b19fd02c604680b128723412058c08d05d60d040df808d15862e4c046804305d60d041b482350b3a15b40738c2910a21d8436e84e505c61f3c6e185cd019602c4487924086d306fc5b4920909ca30821a0c59f16750bae17581c8861f38fc59d42eba8720234682830f011a0bac046830f06821e541964341811a2b0a175c2eb24120cb60df8b92861f02340219439158634141e18c2f167616f49be93750aae0bac45b881486030fac7b942e3a41233520f4cc4f1bde2c42046c59b011a137426f830f04860b8c3eb8ad7152e0c0421188e911e2292487c886b03d206fc53042e3861e137c046859b05c62a6c21188a3287228fc87d8a9d022206fc52a42e3861e090c26f808d0b360cb4a1c8adf041a0b8c21188e911e2293c87c886b03d206fc533432d861e137c04683c315b616f41d088a30d5e23a415088f50aae1ecca3541e98b7e0f040d881af0bb6037c09c81e8861f137c1874327a8962e32188c1bf16dd) (ReplayFast.packedGroup 6 0x664143803b044e175c008855b0e1622b44098ccd05363012143c1bf0076175c0088b5081f7167401f80a10076089c2ad85bb0bb622ac40690fb075e028401f803b0bae1e340c680fb0333109c20a850922c903ee11385bb0b3a156c2ed81bf0871028601f80a1033206fc3e4803b15b6401407d85d905f6024412088ab101a43ec14383af94e63bbc40b91270152048c3a4836b8d420eba143ca3d00fe29220ccc0a1007e1f2407d85d9033202441b581bf007603ec2eb878d031a167412088ab101a43ec8b2825904d60376539912701521fda050c03f074a1e340c680dd1a761be4143836301410a1e01f80fb074a0f6414340a181421954046436b89d2348a191c5ad06d61492050c66307b2063405041998f1a0c8a083c3c30b3e34f426287630ece1b84083403f807e06640df8a4b00762c1c135c4e9169506660cc826b037e0f4c01d874f07ea00ec36382b7031a0dba1fac55b078604a45858b51165a08d42ce8241098a17fc45486dd0ec2212ca3e93a907f90fb63b48aae87a717441f6803a84d706640c681bf07a616f4021874f0ab60ddc47f886b04d6292a1e9c03b0bb20f4c07b809087a716f42ad837711f223fc87d886b04d60e4e5248a4d00fe28f2135c4e904d6176a1bbc39316950dbe2ea836e833306fc5a941898ab6176453980a9245a15ac84c403f807e038a083c5bd0b3e176c455880d26fa456408341138c2e18640c484891fad041e2de859f0bb622ac87d84c50f1206141d182a10f32107c083403f807e0a54089829506ee167c1e9875b27a6228435081691aea22ac406884507ea0e7c11a8199024609340eb83ef06190fd63ad910318950f4e2cf829506ee1d3c6ba88ab101a43ec2d68d270746113a1bbc3d31142156c0b4411382260f0c2cf83770eb6228488181690ab6131436f8c4486ef0f0c2de87890b3e06143a783d3098a17fc2ed86e10dc61b7c3b188ab21f6348c1d182a10f32107c3734113878616f42cf811306ee13149be86df15a90dde2ea818d0f16459427c855706ed044e1e185bd0b3e1d3c1e984c502264df436f8ad687a7156c3a74295831a03de32a802b01d30a540a8403f832600fc2cf83f701d21d3c07b83d30746156c6ba88ab101a43ec539883f0f350f4e2ea818d189a1b1c15b836f89160edc7a6914725a61b44396403f8baa06341b7803e81ef0f0c3c48709092a167c0c2874f01ee0e8c2ad8d75098a17fc15088ab0dc21b8c3b183d281ef122c2ea818d076e451c62486c71e9a244420b40e98baa064c0c68243007e1d3c074840b073e167c2d6855b1aea22ac40690fb07ea03da205c5bb15be156c9be42c38ab6044e1e18789046a0e7c2cf81851aea13142ff82a1115222ac45986e10ed21ab442f880d083e0b0c089819881d30f0c3c4818d03261754121803f0e9e16ec11a839f0916167c0c283b725a6102c2bc8d7526fa17fc15088a90ec21da4350885f155e3d3415d83cb06c63abc074441780561a8a205c74f0ab616ec9be8ada87ef17541f6c18d07bf19541db891c87a743ec20f87990c4a1a5a1dbc6ef09161ac422f81d3083644d217dc18d05f50ec61c98ccb1b422d021d7c25927810e1e7fe803a80cf30646548e47164500fe2d983b1230638649778067093a00fc8fa4373a1f611421a0c12919990cb6120809086474abc01d4285857a0eec321422d8732168c0598373254108a60438ef68443122c2d6917523ca450a0fdc1fb050a191c116421f863e2baa10ec221043a087c1148f04843b420c10e8f38863f115423084631e4508868578f1b044241f214fc29f16d90c7603d815a85ef2db414f8b7a85470a8c68442ef8fba1b6a0f1c5af03c509a61cf8268832f1f1c0cb42dd97960af45e842d187ee23aa164c3ef1fbd0aae0a0816285471574670429f83b22d7a13bd30d23f101361db85b725220132122c38905920c5a0e6c23310124c220e5c1cb039a217a11cc3a30d21036e11b83c9056e0e9c3e7866f0d8a19ec2c180db0eb1085682b93d50bed02ce05f945f1b69006687780df28b5003e0288dcb0c721f441d585ab0f160f2415882370d9202cc316801903860bbc264841705a2003c897892683c70ed43d493d30eb1065e81486bd04ee0edc22340eb86ba0c746f7403b81d6085401d40eb81d606fc0a980e3032e1764046809101d6078c2ad9327048222b44098ac305362faa0f1caa909d203ec65b40eb8bb2023411c80908077091404680eb0232156c0cb80e302a617642db8119063e1f241c3815d03c640a480b856b0a26143c21f80231f9e4054255803b0812400443c87e906ca404416e894106be3212122c0eb037e023407581190473065c0a9855b172632e417b905a81d703ac0718239032e02340a98cf50b76156c5c9829f048a465c65c429f990a0aac58e4245824e2cea0f1c14302822e0a0cbc1e3037e065a0f4c5fb03d1078e0f181970e3e038a0f1c19701c6054c04681e50e9e0bdc12088ab21f622a487c878d17260ab46fb80df1a0633fc634807f025a30ba0cbc19701c6078c11cc5d70b02038a0f1c19703c6085678880e283c7065c0718153011a078c59a8ae3042a16643f042158f920ab489f8b1083d31bb412241e38b3e065c0718153011a1f2467a8241115620340f182ad227e07a20f2d43901c5065e99380e307a61e340a9808d0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x16d4169801b056a00042ec81d50f9617e41718585023205742ad8141202e15ac20880d302663cfa0eac18b160e0cb40dbc0f7023106ce2af8cea834703c458380011751041627484e3157103c601d85d90002071412f80c711de04cc1d282d30036068c08283eb1f76182416282c7265a03dc0ae845301e2037604980dc81e316b4208843123ae03c426741058bb200040d181c5026606cc082855b023104162ab85ad09ea48648d780930d1e041492341b383461764000847505a6006c0e2825f018e23bc099932d01ee0574a34801f08a606cc2b58093096106ce2d68411086246148eb80f181e214920d1c5d900020714169801b07920e94996824507de0fc40d187d504be23bc2e9870522ca13e412484a8834723bc099875b099626220ccc001208505f67e282a904160dfa0afc8db20a10536a1088aa829711348654135846e068a082d09b03aa3c4a06ec2590331034e0a781d310da18ba04bc6f10705000601d800105a64d4c00d400185a6006c080803b03660b4c00d913f037e0b4c00d8d91012e0b140d980dd05860b4c00d83d5031a06dc1d282b107d6156c0008fbb24ca099c11d83090a263a6a000c18d07aa0b1492c88a10422052c09a841d029a101c369800126f2459204bc2c30a524b8473587dd0efe06cc06e81a905a6006c13c85d9074a0ac41f580d3058e057c03c855b012e4c0c2b540979f7e041404b40dd837e0372078c75d0eaa132206ec2d30036040401d82d300360f540d983a507e6063406e8237041e1b3482e831681bb08140d983a505a6006c1ea83f308ea0b0c6c885bb0a520b4c00d813925c239ac3ee833301a63e0c07890050bb622ac45690fb10260e4c1ac817d02462b6c0f388db0b5a43ec40680dd266a079a102c8a1036700ec169801b1b2206cc10242458f1a1e2c3ea420587de0e94169801b07aa17640168205105e1f541f8828127a6132c122420585a6006c01683a5031a176410282c505021f543f387db07e24cf47594205858614a4169801b005a0e94163815f00f20fc401683d50bb20a941c4828104090cce1c483708633494c39842c3863202341614319852a0b0e3a781691141081695687d4812f3efc7ba90db21020c6404b80610cae48541024211847a4c920c4c00b267d006e10880fb0022006a01fc78d0ba6134a00dc03b0ab60e940c482ad0b3a167c00d83c706c60b0c8f3875b16a23944191401b8ab606241e08141055a15bc6ac87610b3a00ec29485d902ba00fc583801b065b0d04693401b874a0f343e58dd3202e006c3e0856b0dda161c7a6919503a63f6c82e403f855a167401d830711421f2401f83c11a9220a447f82ad0b3e14a41d88b52860f348c17ec4e915b5062601d85d905fa0cb41b182c500760c1c58383a5064606241208ba911563694573432d860e50e409443078076176417e83070bb20714191c3631f910c1e1838129971204a45d54307860e0c8c01d8e5120850c8e2ce8241115643ec5d2807f16dd0c1e7888ba885fb39440e242fba2a20fac1f8901085eb4b7414142c382460f042dd8529055a05042b784c31ab20d643b08f630c2245ca0a9c49502a508460088211103d0a3604685d9265a03da108c0110422410a113c0f701190846048808c83cb08d496d41898b3a167c5744107960e079207dcc55002200ec2ec81c501f62c1c5bb83a5190216740838c13056e089c3638ea928ce0da46414107960e32042ce83a1020e317c1628363031223a41834189878e20b417a41078b3a141c82d88230aae0dcc19940fb953213a463f4091831603da033c28d09dd00fe0d688ef074a1d6c45084cb02662ac2008c03f18aa00fc033801101c6004414a80fb037e2a6411383a5012222ac6418b170252317c16283631b4a22fc64040fb95320a540df80911156203458b937f182502462748b150e1631c2008c03b0bae17640088295012206fc07d859d048222ac40690fb075e2c5a07dc5d700223202033d439007e176403380e3160e315c2ce81bf161e0fdc62880fb0481019e0718b07190216742ec8b07052a02440df82411156203403386c7056e2c5c23783ef0311019e2ad85bb162e2a649be8c12807f041c01f8067037e00ec17e8ca9044e00ec17e8211115643ec40683af16450a1e2458f4c84230904385859d1649041e03385d7007e06342ec81bf020e2a04802803b00222a94a1c8aa100fe23c443580f70659041e0df803b007e019c2eb818d0bb2004410880f7012216ec2ad8107050d0846a1c8066820f167412088ab101a43ec1088749020e3bbc5399127024602a41b5410789d22c82033c03f00ce2a8c13f81bf044e010c2ec80e3020e2c9c583870b195a03ee07d88aa820f1c24071855b160e32a40838b2280cf00fc033829b954609fe2748ca480cf00fc0df8067160e038a033c18d0bb2038c0338aa71502290455282c3012217441ef406781c632ac03385570abe32a4645827f1645019e2de82870b3a176c455880d00cd0a1e592937d1835084610888171601096643d817102d63f3a061c0c31faa41da0cccef11e3a059c77140fb8b5a203487d8eef14e6205c893812301521d2435084b701431634191403f814200fc0df80fb0bae00ec0088227200a090445590fb101a175c3c6818d22ca096452580dd15b503ee050803f0bae1e340c6803b01f6) (ReplayFast.packedGroup 6 0xfc071818b01ee0a1c08c8369040a296a03fc1bf007e038c0c580f70232298c048807f04a6050456a8adb151a208c0b1884510aa1c341bd8a7880ff000401f80e300fe0042048c12101a204140488255007e038c0c588988123167412088ad1026156c01f81bf01222eaa090c0d1007e041c69340fb91320462068c105007e13a4692409182822084603407f876608dc89580d1056209b447e869a80c70ecc0c58062803708dc1e786bf0692006a031c6fb0dee006e1598237079e1afc161820902420d4413740118036063401f81d301c6004408380628023074c01f80e30122006c2ea807f0022063428b855b01f6041c58c85ad076e0e7415091470d4206da0e9c01b00fe063401f80e3041603dc0e984e918e1074e00d8091041601fc008851709d22c5203fc20b007e038c03f801b002206342ea81bf0446041c35885ad01ee0edc3a7914725a6145c2ad81b70d42074c2178227073a0a82113c4e51665088e105803f01c6006c0c680f707f6082c11184e5007e038c00d818d037e0f2c03f83c30b7a1e2400885db0ae6167c2ce84e9169a2cbc3c583ab050e4c0c1bb86cf1fb623e458482a50729088e00d81bf00fe004445488ab11ea20347f58376836f1a04143841d036d082e01f80e30036063413b801b04ce00420dbc02b041502460df801a80ff006c0df803f01c600440c680f71a2a00fc28b8b528037410c0c5803b036e098403f80910446089c00d83870076156c5b78b7d07320a84350828709ca2e32130c07f012200ec5838ba8844f024415542238122298a07dc0fb007e145c58d4091a08609840c58223044e02441b4859d1901088e0c5822705ca0004130822305fa0ab4654859d05010ab637e82fd0292139441287ed1026209c42780e7078216fc2ad82ad028215bc2ce853510420bd462442fd807e0ca415642f5846a0bd2111c26104462b6a172c38700fd089e113811884c300ec583807f84c201fc5d2426189d20982155c03f17550986531807f800201fc1558c7e812300fc641407f84c200ec172943b060a167c2ce830700fe1d3c0488b4c80ff0c1c01d82610dfa20a447f82e528760c142cf80e718521d849af86dd0f161394245807f16822cbc2b282fc860f0984172943b060a1674691803b04c21bf441488ff05ca0c142cf855b060e0984172814928760c142b786fd09ca20943f68813104e213c07383c10b7e32946228141046a208417a8534860f06b41bb430584c21bf441488ff05ca4d7c36e80e718521d84a1d803b0f2a155c7f682fd8b9a03dc7cf89150322040a172c2610dfa208c422803b007e0aac65382e50b3e2d3c2728ce90eca0a1c9818c470d4202a41cc927485cb00fc3ca84e519d203a42ad8d10855713a4130ca9900761764130932d04ef03dc5654261820a2b5436f82aa820b2b7401fc03f008613a401f943900023292021c001154500fe01f8043255a00ea01fc04327de00fc0218277007500fe17284e905ca410c0c5803b0086018c01f859d04820984546403f8b6a062c01f810485cb410c021943915aa0b943a78ba50b7e45fc1828761071a332a172c03b0b6a062c021943905ca0904272859d19ce00fe9818705007e033428c42e5a8722e940a0855b115a0a664098821180509de11b82b1074e1e342e9878522fe1c1407f83210f7a1edc29882990d9a1012021c04310c200ea021c03b008606340318043002209dc172839d0b3a00ec0df94390a2e090445590fb0f361a845a5828709ce2cc2172c03b008606341728062836703a40d942e5808606fc008851716a109de021878d0022063401d82670caa1d3a133c517037e292a031c0f70e9d010e021801b28720a6a021c06300861d3ca1c878d060e0b9413384e904ed0b96021874f14c6088e2ce82e480c750e43c68063044609dc27482fc8647156c0db42fd8b3a00ec0c58a9914c60ab40db42778b3a062c01d8ad518fe2e943ca86551fd9088ea1c830680ff09d408c406380c60bf42748a8d1496088c03f4063a872348c133874f15aa09dc36e840105161d845d28063199509de6228c7f04ee2e92133c59d0a2e099a173c7a700090b8e11a945e859b481447081a684ef1bf407383c104ed0b1e11a80ca80db01b40ad402d805a079a161c2b322450a9615d9310850300041b48b7c84cf2b9c1568b1684bf2b9c1298b52803343e447a87f5279200649af41358ed204d2059c39f016502961c780a48417175410541e58776079212cc715059903c61d580f083d318140f4424981f6314a00dc2d3003508461e787ac841f173444a420b831a1a8a0d1c1a3207908162718a6083cf0e4459441d59f6e425a0a6c5bf029a176a0ccc39903b206620e4c1c90495068e5bf81d916c906661ad82e682fb45bc6b5415f81aa2b1a09ac32b1b4104ce27f84a68253499c333941c81e31f3c89840a18a1e057a016c0bb0969000605082d3003600ec00085d9005a0ac409a81c4814300ec0cc80a101a7156c04881188143066419180d30b3a04a42df85db115643ec45490f9033216d40c580f105a6006c15a80010bb2097c09980f7023205743dd8df728d20d9c06f85390f361e64350874901423d342b585210a4613dc20d834902f904a60cc832301e20b4c00d83c9000204a4a118baa825306640c580010f5604a407b8b9a81a703c40d181990646)) (q (ReplayFast.packedGroup 6 0x1cda04bc365032e0fac1ee83a90b6e1f3c89c86a1160e1e2c0df818b072a0aec045827704460a341208281044e09fc0c383c50f1202f41cc933081170ea42db91390d662c1c35087a5009a1e2c0df818b0a1a0d940f483c70386025c045800d24c222bc7a38023067207cc0dc851b0a26142419893cf20ea083c00040978f16062c17b82e5055a0ec40838187078a07641cc82350f1209349908843057643e41ca8d49014a0462045c1c3009a06fc041808b012e0ebc18a8248812f3bd476a80e70191022e0e18b07037e024c192808b0d06095c07382fc8117022c01f8161009a0ea42db860d115e07dc05583ef005244e43d286b3039e025c14083af049215640db40ab811600fc0269109064a0ea42db860d115e07dc0df833d01560f541f187cf27be0aa41c4922f05a2030c13b828d01ca09aa055c02900de02ac07883d585020ebc870824883ef16dc1d483f1005201bc3d28b07106e05843068093004601c428d851308f904be01f85b7037e04bc159836103ee022c457832507aa013408081d907ae039c08283d901e243841efc3f100510f661f783eb263600a21ebcf9507d63e4a1eac06f0fca0fc41f78403020907de04182b306c216dc0fb806f07e20fbc784432581164bb20fbc2b3009a04040ec867481cb03940ccc5c50221039610282bd027e0ef41ae9191104a217419281f5104621541c6801101220d9404181f727ba048c04680e5079203c43a4802903320fc414c811102a620c4a1d808c83970b7c0d8c03f0409017e31a863b0e6500ce1d18853066a239c474803321f2072c0d7805f03610a8e07383c126ea49148fc400180020a8a16ec00105b90a7e000829e80d3000403443d3800232f2197c001065d00a60008028879f0004a2143bb800244f21d9c00114390ec60008a94875f0004608439380022dd21c8c00118f50e1e00084ec87070004566437f800228521bdc0011a390dde0008cfa86e700045a44371800233e21b5c00113e10da60008abe86cf0004278435b800215821a8c00118b90d060008c868667000465a432d800232c2195c00119890ca60008cc6864f00046644323800230d218fc00119b10c460008d08860f0004685430580022e3a181c00116f50bf60008b9e85ef000452f42f58002305a175c00119190b960008a9e85bf000464f42c380023282159c00119450ab60008a888557000460f42a580023102150c00116d90a6e0008c2a8533000461f428d80022f2a140c001178509fe0008bba84ef00045af426b80022f42133c00117fd09860008b3684bf000458f42558002291a120c001180108e60008af8844f00045f34223800229d210fc00117b9082e00084ea840b000456741d380022b420dbc00118c906ce0008b128347000463b41538002345a0a6c001174104be0008ba28243000467e411380023482088c0011a3d041e0008ad2820b000463e41018002310a07dc00119c503de0008ce081d7000461240e9873e110a00dc6a10d82015c00d40e38b4602ec31140e180022d1a069c21f063e119422c90be819f3c240858f6a8193000417b409180022ff2046c00118f101be000806e80ff17242cb406f8c8a00a2021c0010e8100fe000806e804f0fb456e4011825e00060008011007e009c071935300fd00ee43880c8804f0a6c013808d0aae0044021859f012200ec2ad874f0b5a13d40d98303047251ac27284e919ca122c08893530dee0c9a048c043007e2e142ad803b0e9e0c0c69340438086156c3a7803b0abe03a459840278756004404680430bb2009c04882b50f9e42a40e240918ab60a340484027820e0eac3c5808d0aae033c01d85b30122132c27a807f031a05542e88597244e12343bc8026819f156c046409187f62b2a046c08d0b7a0384069408d81ee0244067808d0b3e004401f8ccf01d6416c09c8d911759024607b80d30b3e03ec048808d807e145c3a7808d06062b742728cec81f7167c00880fb012316f404840fb8736167c01f8517024e1d3c0a693d91759034e07d859d019e16f42ed88ab21f6010c525839d054213a45a5803f01c600443cc874d0e964d4c2de85db115243e4021803f04be034c57340fb81ee010c5a840f781ee16f4070810701f6010c13540fb8086292a07bc011007e033c2cf839b0756145c0718127020e053407b84e9174e040428240f7807e2b2c14a8a66819f00fc0218b52819306341e78237074e177c1ca80cf01920b2c1f2854d003d03862cf80918e56176a03fd043008706fc03f800116fa004401f80e300860244070804300fe00040838ca881c3167407b4043808601fc000827e812301fc000803f1955010e021807f8122004403f82b5007e038c1eb85b500020c440df83a9059a2d8c17580fa81230384048859d002201fc01f80e301ef0da407b40fb9fa64382070c0e1002201fc15a8107007e038c1eb85b5000206fc5b883a9059a2d940d183ef21c10386070807f007e038c048818b01f6156c12983690282209440988210d3d03de16f811881c301fc0838ada81a716f42ed88a911ea43e43c48153030e0f149e493e326be369c0e580e10276193c349811280ff00fc071818b064601fa068c0831ded01fe01f80e3031603dc0df80d100fe024408c8ba504a6050414c882481a313a403fc03f01c6034c048807f073a0a840df859d0d42) (q (ReplayFast.packedGroup 6 0x3ee19d8079249e03ec336866b025103ee95f9253067607d409c835903a6076c242813501f607048124135867601e47cd914f1d66409207dc31f065a04d407d41db86764b820e9d253067610fc305814a80cf0b141e38066823f0e9420c4113854a0dcc1bb826703b208b2079c143065503c601f82de81cb026408f829a808703940a980f10f961f3c0a681130652010c1618397042503c6072815301e20ca40a68d3503a6054c02182c3057a06fc1b9839b024e061408981f3077e076c1c880f306ea43cc0ca83b9015202e41bb8627054903ce0a980430586074c0ed8391003203ca0edc113077e07cc1ae82bd037e0dcc1cd812702a6076c15282b7074e07dc119820f032a205442c820704270204183420f854a02a405d827307760dda0fbc39b057a07cc08983bf03b60a940c28375050a43cc0eb8195077202a49e2837683b7061405c82351a1903c60a9949f02a6441407841cb854206fc58541c9860606fc12f4107823e02f40df830481e303c4072810e81e3064c0e2832b02a6081458380f105ea0a6c309881510b250e40408101040e0c8a078c1cb073e054c5838193023e0eac15e82e881cb054c0e4837b293e03c40728b07040a44142d7936b0d42041c199835106820aac82b8235017a0e643d141078b8a04fc8c8882510ba0234048841305bd03c6a4f836501e103960d481c528720c9c083803f01ca0aca0e4c1530f9e0dea0e3c3bd030e217c119894a80530fbc014414b838e052c0e48f2a839f3d7c81a415f9a4a369c5d2415585be0d84048415186060d8413b407f8b52122c03f411f823e0da405f8254823f02f405c826080fb090c03e815e820b073c07140eb8ca64b3a071c433009e409a065c5a7207d02ce617830f1a0502060df820501021e4c0598155023e054406580f709b60dc2065c3f700d102ce082829506e2081404081cb09b6049c19a8b9908461a840a981cb01020a541958b2b057a0d741ce85e9024e484c0eb8815030a1e1ca1c80b3269e023414c81f71ec102ce07d80eb077e083a040c081052a0dc204cc0bb22d90206040820509c2054a040c1cb04260874040837b0132364407882b50dee4dbc3e78318813308141cd88391032204c09383cb0132037c08488cb027205e41ae836104d5026670b809904090206102821d0426049c1cd93d91ac64f5c06f808101331f3c1d584db1072205442585a30176038c0418281048209fc10f83c3046a0a24061842d0dba1a847f9913881030e6c41c88151096206c2d180bb024e0ecc1c881f302260a941e18235018647e407180cb01660a0c35286530102126416082bf0132076a10ed10506f5084e1b991050f9e0eac24a8205036206a458580d9017a051c9f0836103b2412c234420f90be07de1d382b725f107ce3c48787022506ce11c80bb044d00ce1d181b30b8a1e2401941e98d124f0c34741c9838e112c79941c7829611842248f2c82971194231814a835f06bc22b81c68367171447241af835e11642208f2c835f3c8c22690ba83470d1c98a419da13e1c4484d4033830a1a9c01941918b8a0f147c781ae831f0a640ec82de828f08e40df8276821f0bf4082c1bf01c1006600c83f1056a0cba061c39f033a094200cc0c3075e00640829439057103763fd93130ffa3f5410e40c387e20adc06e401980320fac1f883e7076200fc124828103b2090c35080c320520e441b086af036e16d4166904881870a041d881c5007e09241cc81d9037e06cc05c812706c2065440d8819108e215c0e440198502043c0d182b707620ebc01f824903b20e6400c81bf036602e40939497049d00661c9810f03460adc1d78281076200fc12481d907d60fc41f380c307222c1c9f081b707f202f41a8824f0032210a061c3af050200fc12481d91f72030c0db85b5059a4f1a087c3f10e12037601483b0818723740d940ab8386521a02cc48b0b920162052c1c316210166886805909a100f62d4803d1bcd025e76392f52219022e2fd921080fb035405c8b3e805b01f46e58369055a1aac1c14007831e00b4229800b000d00b61f580ff05260ac415a808b07920a5c052802d031e0df41c58191031a007c0ad824723e64cb439d9238805b030c2ca837d0316162c2c1838b22e61f1405580550d42025c005840f1b360fc446d8df5097201f40418d451a5a0d7c0164097915e025a055c18d031e526406183f10155030e1be818b07161ad2055c18d0156362c06180dd017229445368dd1159503760c5818d15c22bc46e88af6818706345aa8bb31ba22ee2055c18b031a2d9c5df8a7d15fe35c45ec40a581160a4c0c7858b0b2206341e480a522e652642a7856326590296052853f052e084a052c58b0b06229c996408b852e0a4c2ca818f071606341e4808b07d60d341a7807302b61524a0e408ba65a0fac1f88297056a0a4c158808b006a06340c79499014a114c055804f008e455c8758a6f09c22f6a055c18d031e526406e40a5831a32945e98b6106ba0c2a045c5950316162c2c1818d0116024c0e283f1277a4a7a045c3eb0115001e003810f071e0df402b86a1028d025e6cd904d1a51022e6cd87fd1a51008e0e183a90b6e1f3c89c86b30116008c372809681170ea42db87cf22720fac09187a50e921a845838359037e0d940cb808b04ee088c14682410502089c13f9057017a) (ReplayFast.packedGroup 6 0x9fc1468241046a0e6482b82150042208c13382db05b216dc9b586a11f4d02b607383c1030e06c47a58d9511be05847be8ed702ca020c0d5827f051a056441140458032039c15b82b5017a09fc041821f094251547da8ed708f20114976869c814b0ad415b807d032606fc0e1801907d606c405280e7015a09fc17a808328720d840809057104e202c420810d046208ac251867103ea037434e944f203d02b60e18019056e064c0df81b107d60294073807d056a02f4056920503d63f54470800d1d863d0c0b88f4a815b01f405e81c300320adc0c981bf03620fac05280e7056a05547ca92611ead02960e58107028e054404190791eae058477b407d814a01f405282b70536089c1b58235010650e40908789078603a40df8305030e039c82b81b11046209c17588452622202c420884f06c207641cc824d057e0b0408681fb046208ac8fc861d016a02b40fc826e81d30a6c072826101630e7c21a80f0814b0ad400c80a5056a02c415a80190fa607045b980e9102a43e412984a518c503a615b82b5181a02e400c80e914e631aa03ec1c30fa650e415b81c107ce0fac03e80f5167d01f60e081c328720adc0f2807d17de30cc5cb8083073e039c0868623100e15b434341e587d60f9c0e081c30fa60adc07ac1e50b56372c94f86b30e46372c35080510b561e2c06c85c9114200d4469850f2536024c04280f502de056c779850b097e19fc5ae80e71d8507960e182b703820f9c1f583e104e62b8c5858af5167a039c82b83a10106209c405884f021a079410081e684e709cc6188b9517da02e4073947320ad09ce1398295017230ba14ac5a507861e245398815103643e4423905716ba2da416394930576075c0ec8b7928fe0c22149c7d3006903a658382b50fa60a4c6da80e911422402149cb07056e0ad46068613293e302a144c253104620340e182b7056a1f4c141808305120ad40e18b168513094c60988271016208c40680b91c8e4dd46da810d0b3231ac06f8285806a37a438c809685072f145768e47175d02ae15b82b5015509f63328f0084e70e8c1d08b0a84df1b842e142638c6a3e42111cd0f04462fd212bc25715a9097e67f8c7f1a4a2e945a587b11a45095612a8b6284af088c53c425584462e92044c43f0111094621f8678849f10fc1c34249887e0d9a123c43f0811090e21f835a846710fc215422d887e10a2114c43f0849082e21f820a80ab117402a42238cee015210fc4db00a9087627380548437116402a421788ae0152109c46300a9083e2ae80548413113402a41f7889601520f4c44900a9076e220805483a7119c02a40eb88ca015206ac46100a901f606a807c80cf0d8c033402d8d4200b2017c44b005d018603080ea805f086c01741bb88aa01520dcc16926d61d3a0d7c237074e0f241ca418d9dae3b4410b8ed2810b021402a407d80fa30ca0c2c15b098e1cc20c0c1e901a503d6336866102b5036e945835281a7034c2438054814f136402a40498f9e0c0200dc1930092006c0e240498326071436382b7031a02041b7401b803600ec02483c701e20e6c09383710b4602ec3098819102605e409c88cb01be188a024c2b7074e03c41cd8127032606141ac848326aa04441b8808d0f9e1e241e180bb0c260dec40a8081258223d40b482d70b82217c3da827d288d00ee04180908037063415b83a7078e03c4093803f032608dc06d80a702aa00ec00d887104de01241ca81d701060aec95085a504cd006e11b86c1003603d418b4049846e0e9c2ef887104de1304859912f009206ec09b8ede80771b1c01d400180aa021401f8193024e03a440c81c5102605540c080810001009e0138aca831f063c048419b86560d7416f4087810e01520a5c485029601520adc481035e0152094c055012608a208ac12b257103f61f183e9072903de03583f11f7903be89791e8812f00f497280971bd1015607b815b022a33ac0778ce5156e015467680f701fa309c0e08b8d04c6318482b87b1104604a466940fd956e02e408a8ceb074616940778ce500aa33b407b85c901fa334c0e08b8d0336205487c93c920ae037c4cf8c6081fb03dc0fb849501de339407b8243022a33ac2d287d3156e015467693750f62205463090f907920ad437b93c90e621cbc06f863101fa1b6208ac1d31662015467680f7156e07045c685ab01de33943378c27160e334c3e98db5102a43e49e4905727d6037c6308cb3056a1bdc0dc40ef956e03dc0ed8ceb0fa2070c5988115107a309c1cf80b901de205487c820881df065409380ee841303dc0ed8ceb0fa204540e08b8d00aa33b46af848b0b561e2c9e4825301be337429d8df517c1076e07b81db03ef07045c641db80aa33b455b80f7287631840ed812502b5076e07b8ab7184e38fc0ad405581ee070402a943919c9074e0e180f680ab015408accd309c22ada077c8a11915015607b85a9171a122c37591890f9a0f3408a81c303da1d8436e8663156e33ac5988c610b4a0f0407382a303a6309c64583a703b6208c413880d109e29cc14480a90466129425b80ef0d4201545f041db81ce0f0474681ab0e9e04fc8c98cb283a72cac40a90f910b21dcc659919319ba3a3489f8c6083730aa4398820906861a320adc1c3166104d61048fdb037104768778353069e01ec08e815a8253203436385b914e5)))) (q (q (ReplayFast.packedGroup 6 0x25e02490330a5614b404b903a8157012481980ab03d240c2056c5c71e0502ae02490330eea376c0dd80d5205e0a4481a40a5839e0092050c65d0e764cec6618780813346cc1244097867e3fba03ed1e3117901de263903680cf44dc12340498092179481e4049a07a06c40aa83ef205901163288659206e0f6c80e403d866e0bb2010c021040a0a4c01082050b92070c15b82b5008a024c1f5803d01620814245807d0bc643bc7798a78807b16a4391871d007a3e7c04b4045804208140e187d3056e036402287230092019c5618065810e024c03284a109463c92032c0870126019424f8eca80cf011438e8021040a172415a86350842002c0e0926923f9019604980871d9901261028dcb01b229a451d8a7114f602fc4014045856e008410281c301b21f4c0228a69147629c405f80491b96200c53d4049804229c410281c314760adc53482b514d608d43508268808b008410285c90fa60adc15a80450e52024c033853326c607041f5806521de012437f933f0c7a003424b4067808a008410287d30e52024c2e482b7056a0eac0e0806507d643bc37f88a127c101968fe815b00164892024d0ef087a062437f40458042081438c8dcb15b600845618045056e008454640458e320adc0108205038603643578093008a05f40758ecc808b1abc0438f38805f070410240218092019c01780df0042011400085a90fa60adc15a85c9253e480c1f5847100c901260338049005e039c06f804500021f4c58382b52872029403b8bc680cf012401780e70042011458382b7056a026403382832872205446b8bc681331724000407785121d3a033c3eb012600bc06f8021008a000415b82b500cb122c032914700fa3b1c38e8098805f0004463802e80cb451c38c8de6805f0114583874f009200040e081411bee209c405806502ba0fac01780a9015604347c28177010a15a47c5402f856a011400087d303820124583874f028201940ae83eb1bee208c40682b71abe019c7a2810b1d9e103404980051eee11c423b847b1f023e247c3802f1f19019e0108077008a00040e085a90fa62c1c15b82b5001a00f49b491430e464cfc01a80a10dfe02f2032c045160e1d3c0248df7104a204c413880b104620340a0802100ee00043e982b7056a0f1c05a83eb00ce357c03280c3071617cc1a6406781523b1c0868067010602f2032c0b5008a2c1c3a780491bee20944098823101a05040108077000207042d487d3056e0fac6af85dd018602b401e91431b0a1c6439180350142149c2f18085017a355c3ec80648187155c7a28f85021605ec7678123081a024c002811f08f602f41128f8c816b0114583874f009237dc411880d004201dc00081c10fa60adc15a8095016a0f9c1f588b9221234c406380c31abd031e2c9848f0476068c6df80bd01060632061c04500020fac01080770b522c1c15b807d096e44ec391851110b6047c05ecaef1762391c5e640b5812a3b1c22d4099a2ba3bca024c09901be0122058c719028a0eda04cc001038601dc0228001038216a43e98b07056e0ad4a1c929f09160fac03e8099015600f48a187190e4600d405085e316b243bc37f4099891601f42e4914701321c6438e8b551bce383442d4099891601f42e491470dba1c6438e8de71c1a216c5ab8b6515c22d9c1e1918c80fb236c9b28553227501de1f582d3008a00040e085a90fa60ad402480ab001a00740e185c9253e379c8a181370e32178c03b939d0a1e078429340498092011400085a90fa60adc0e182848093231c0004021838600060788019008a0adc00081bf0b6a0ea403e81a70152026414f80e70042020c0ec810d100e43e49e494390201008600c8001037e0adc0788099053e01241ce80450b6a01f41f083a9034e031c06683eb056a09fc11a802128720902010c0e705a6415c010882705ba0b5416c884f06da07447be4099856e00640788049073a00040df80450b6a01f41f883e10752069c05483eb05a60b340c982b5013209fc0a3823501ce092c42190f928524f24120409981060d8477b8129289e0b9a03ec2b700020ea407882d3008a16d416681bf003205541f5807d0132039c0c78ef71f2a042c18d8f56813309dc06480d080fb000403e80f105a6011415b83a90b6a0b340df82b5289e026406482e681334a5c1f580f105a6055400c80e701ed01f607882d30126021403e872302aa0fac78c80d5042e3c5c2888f1480fb0004022819f1ffd0006078809900fa08e415b827f017203c402480010b4a006411a80c30d420a1c0224099813203c415b81d90531026602480f1073a0b4c00c8045056e36fc05880991c1a21ca058c10b010608e413f82e31c8d026607882b70ce63bdc1b082d3047209fc03e80b91dba2524762407d824e08e2024c2b7008a2c1c15282670032020c02481bf0b6a0ea40a680e703620b34161836103b20e6403e80a9034e0fac1eb8131115e3bda03ec10d0fe2524a024c373017202c2022c2b700fa011406c8099016a00641f883eb0362037405e81b102aa012206ec0f10132168406e823904fe049c11a86af0185037607883611ee502f613382c306c2044a05ac7d300fa00d410f40ad856a513a052c567085a20ea022c1c3036205540e181b1056e06fc05280c903ae0ad403e801907e20fac02280ad24c2513ca1c8ec90106) (q (ReplayFast.packedGroup 6 0x27403a809b00e60fbc36580790fa206c43e7878b0316026407e825d019d026e006809a813b1e2c08180a304e9026e84381ef0135025e0198083037e1f443e481b10f9e054c0aa83ef0d96006400e80790b6e1e2c1d4818b1bda025c0d391dd0956097403a80fd0132135404dc277048250ec14040998d2a036c4824097833e033a041c1bf289e006203cc7d1006100663e88193021e00643e487d1007b04bc12040198fa206c43e78153006605543c5943b007a020c03c8019011a0d948c587e51e121c0ca0940898326043a01ec7d1011202348c586dd007a058a044c7d10f1601e6096808c80671f440d8804d011100be2f893c8805b029c03c40279e1a084c84a4007805e001c56a82050fa600cc2528205005a2b2c3d5877f004e08143e981432456406a019c2050fa608145578149012d00be0038ad5005e298c1e282050fa6008423a8ac30b462a8c8048096800f2b0c2d183a30d4e001c21d82050382298a016c1c114b1001e56183a31c9a23a447a87090f561b7436f80330132001c56580270efe36840168a9328062962003c0330dbe1b7456183a31c9a23c487986a70b46064c10281c1066a239c5298a55024602a41d3918b0bbe08dc15883c91bde001c1368a57204e0bcc12d409980661b7c56183a31c9a23c487986a7040a070452a8193066a294c09382fe80672b0c1e28032812f12945654069877a259201ec13f04d500a60149439040a00c40df832f07de08140d88155008a00ec04b40298362081401e8069075616bc014929b0113063c01880028053081401e80690b5e026c04081b9037e03840a980f107360114014827907a202740ca881511ea138404440298362081401e806901e2026c0df801903c608dc0148098807b06fc0708205003606c401e8021037e081490288e11b7e03940228f4e813706c40529313013600f6010803c8137081405281b1037e03840aa80ab017209fc0418029008a026a055c1b102aa081403483ab065e083470680d9095e132c0c0855701e201141cd81951032204c3a98090814b06c40df80e1040a0554022801b065e0bc404e80a5041a03bc16440a584ca083204ec1bf040a01140d881550366020c014809b8062025a04cc205008a0a040418361012f2e747844089836e4fec090402d805a1b5c060407d820209040ec82b2808b0114070407b843a087c67f407999fe087c56a40778376086c7a085e51e6901c684f85e5212d01ae8c98cca80cf019c10d82171e31019e78a80eb214d017610d901280b73cd410490cc80ab01540ed82091e510156798821b2179013e10d82132181007e00f8bf4809303ac86b4047808e430c10d8f36808f06ec1098f28808b049c0784025804a00640d8804d007b063c0014025811a40a42fe823703620064012403781020bf2018c02107bd00961da879f0eb1007e5ea8769180d004e10781b8800b37a41318d5e8007001477a80031fde01240b690328007001477a8049206605cc0bb8fd1205a007c0028ef5002640c4001902f006e40d402490330a5214ac81d865d106640e46eb887511b2025c0ae87810e6a4aac16981bf05dd007e0099031006e40d4929901d0cb2001477a805d009240cc001902f004a0152009c0492066001477a8003205e1dd46ed807b02e605dc7e8902d003e3d54250810b0025007e08b804705c2007c04e82ed007a06d2009c0051dea01248198003205e0154018824f00ce222a001c0051dea012481982130006001477a80492066042c0848f551f26004c0224003806e40d42359031009e001477a8049206605dc81680fb203a196400180051dea01741164003800a3bd4024903302ee40b402d903b067e05cc7e8811700ba21fc4408885100a22743fc8243011214a4001815d1bda06a40768f9280b70124819800500d63bd2027c037206a18d40028ef5009240cc027846b206205dc041902d01f6407432c805b251640ec035c8770a5601aa02dc0051dea017438480990459013e0028ef50092084c8194037806e19c4002804901a500de0028ef5009240cc01b851b008b05cc7e84037800a3bd402490332072187c01b8177205900de01b903100f6001477a80492066074c33880fb203a135402d864d280a22f446188b5113a4b340b983131fa245ac2948242806f001477a80492066074c338805d0c9605cc0bb8fd1205a013c01b807d280900de08b84d500f20cec0fe93291f36007c11e81fe804b01ac119400581560014236903108f240d43258025009201148194005804a02ac0249033006e3d540209031000a0116022806b910222741214045804a08a40554005809202ac01b8f55008240c492a804527420012020c071251100de81780250156012481980370942090c44d8246804b026c0248041205a00947f780fb203a14a400280b100d640c43298076813700947f780ab008240b4294800508da40c404b927280d714a400280ab205e01ac7aa80b1206211cc26380a5206901ae2948f5b000900960558049206614b48188473206a11b48178041205a4d5c974901d0c9a14a400284c7039e01ac01292891ea90106294800500d602ac02490330eea376c058903108e611b42639035205e40dc0e7862102ea191c01282511fa23d5446080410136223400f811b256e082c0d28495211102c602490330a5a3fbc29493050009) (ReplayFast.packedGroup 6 0x4c04280110052359c01584ff0086165c0ef809e8053013404991550025003602680210e66017c39886a105f2015c0d0800d076e1082006c6f70019009600980330a1e014402680930d1e49a431a925d0042181432d872f05f20684012841d001a096436c402580f24d42009c033005a006c28780510e9e01340498013004a00a4347925d0042196c39786a100ae3bc404a803926a100a6287801b00a21d3c0198013004a01340498029008a3bb412b80210e6101160098033009a024c00d8095008a35541a581f71a9900a6287801b00a21d3c0198013004a00b427f804d0126010c014809504fa01146a681f71aa90116009802d009a024c02282571e7901160108733012200e66a18132805334e469b8eed0b2e07dc25e8eea804b05045314013809a0262005c22302820952001c7330e621a8402b83b680030004005821300b60074001400b80023cbc0f480a100b500165338a65000e28e2000c00100a6028c0058025002600bc24588d1007200a481f86d1000900e604e88d08027028c00980259d3e39a431a852e8027002c009804f003a4322009c0450016028c029801300fe014c00480430b2e084c27f90d48027458400580a3097e12f40098dc10012086410990d50a1e14448348fc121ba420c86f8fe900c2440401c4013892212f425f857f0016028c21b801b0052011401891610c6a4d4424b804b0106020439d862922421c9c13881a1151a084c0ea400b81463c9479c863500261084021800b21da018c00d92a300621c9c01240139ab6014c017848b00fa13fc04680131e69028e07580a101aa3cd2050c01d1e81027627f807c8137021404cc08714f1025e04b821303d23cc204bcf370412433a048c05f084101de77482171dd9000603b8000800b0014000408d815a0002044c8670001020e08280008103038c000407f8196000203ec07f0001016602c8000801f003c000407b83da000203cc5e3000101d6886800080e718040004071894a000201ac03500010146028800080df357c000406d9b960002031c5c7000101362b48000808b172400040438b4e000201fc5cb000100f63e9800080771f4400040378f9a0002019c1c1000100c62f38000805f16a4000402d8bba0002014c21321a900960008f0f042601c2011c0230436085c79d4023a18a03ac793401d8bca000200dc5630001006603d802d1585005e39e80008023070c000c00104090026876800b26a1000e7a0820921a5000601f8009000206a401481bf002203842d282df05320244379832a8003071401f8009031e00fc004801d0002000a008c01d0e12010c18980290046005c0e24009803a50e40088029038a005c1bd801d002200a40e2803f00c6023401283ef0032006c00080090392039c789944f1f65002600e80110052071400b8063011a0f3c0f98111003a004401481c5007e018c04681551ffa00641d3837f05fa0dc40c380e70b8a415c01785a1104602a425180af093602dc87d88630f3a1ce42d881a702463f8c09d813d02820022012c01d002200fc0aa8029038a018c0468019000200940738f09289e3eaa012c01100520bf2008c01d287200fc01282df00620bf400e8709008600fc01282df038a3ff419582bd0ec2004408c839d0032066c09f8033101e05e40bf81230aae16c442684f50a42147c90390e4806704fc3c3801d000209ec04683c9038d00c619582fd03320e32008c03f033614a41e9815d00221dfc1c24025803a1c2402181bf01e2038459581110656205442c820701020c42011c0250299007601f801d008a0cbc011816900620fbc0e2802903363f7c17780f3200d00960148328803b00740444023806e06a40e2801d80460cac09f803f03360cbc1f7801d003206fc98c40238046005c19787d50b9e054c00e80190752062c3bb8025011a00cc0f8821c80670f040738153065e1f5414586dd0eee09141f781390356209c405884f021a07348fc84e101520d1c01988fd037900ce110829a804b005c2a5832e8047005c3a78141007e06fc0aa802312de01b417d4023807e055419783ef003a0064784401d838600c200cc1c30075000e1d480030b620b3200bc18b003240a400e81c300620ea42db87a50c721e2c3c98025078e0fcc197803f004608441c486b3002e00cc0ab932b018900ce00b8033003a070c01f8019065e0ea43c98025205200c41e383f30046062c2db87a50c721e2c108823d0712055458386b30d4206fc0c9812b022a234c05480d7029e04d43bc804b010a0d5c23f81390aae05fc0c8881103920a8413b884507fd00ce00c81c3065e1e4c01281970079005e00e81c3007e006419783a90f26009401883c707e6008c00b818b075240a42db87a50c721e2c3c98025078e0fcc1978211047a0e243598b07037e1d4408a88d30692035c09a8731012a02841ab4017802e002c2224025865e1c24021401d803216dc0e1806e80331e2c0c587d10362006403c801d04f20f24012879f00661b2c0d7823701fe03e402684ab03ba0b3c46484c9054e19847ad81ef012101362db8114803b01e43e887cf02a606c43e481bf003a1e7c0128073009a0bf4001943b00f901ce3e887cf02a606fc3e481ad09c201ca00ec5b7075200743d44073860a0484a1d81b6803b06fc3e887c903621f3c0a98033003200740aa8083012e))) (q (ReplayFast.packedGroup 5 0x3524034806b0e9d000e008801700060eb4044800f0016006c000801f1a09002e00084e11725000e000800315ce2ea45cc80128007000400e800700322e640058d050006007ea1d8c6880330064000401d800e340c00dc4e10001005e0008017003a001c0598b9918921aac00d401d96a22c2c3548007003700240be80d90dae183a00cc4e11675005e000803b006a0872009c0071725000e0008b3b1a0602cc682812517250006003801100261eac0018001007600d2000c03b000100563b080730001004e0058adc801f0224007400d80762282004c03d006a00060498001012e011c004800d01aa084c79e400d812e011c00480491e6d0026038806f0011001e009801524d2104400683f10002004c00a8203000e009a00ac013005e450c0208015001a0074069401591a2004c006865f0ed5004e03c801511a23f2c0094015801a007403a8f6700f200340a5871b0c6a196c00b868a802701d401791431eb6056a006c00100dd002e0218037007e0004018400781aa03ac785400586f233fa001c00715b90006026801b01260034019802502b600041f583e1000600a418e815d05963aba001c00d004a0134049800107d6019c0108023003600cc0b5816700163b846ab850300fa0062000c01b003e1d3c0268093001a00940ad8011006600b400e80430056000400980030e62061497a827d287200540d08005028200a603b80eb00b9004e0ad80131e0200e404740138e9e011404280130051011603b800b1e7900e66e08f0104fa122c8a1808b064220d2015c04d001a009400e86a111a21a8439980188053095c02e4023804a0074006859500460fac02b86a10e6644d40ce834515a9008e0268093001a00940ad834b003a019c6e9816b1acd007e026809300da1a8400f809b02dd007e021804d01260074012801b001a056c6e088a100520fac1f0802b00a21d443ab806d0a8e140401685810f1600cc28592b706aa19a4011801f069e0e0408e402b9de60a3c14e4029809a024c006802502b601443a8875700da151c3508501005a006c00e80430b021e2c6e0873100ae4adc15480590031009602680110036007400680930086009431880550d1e008404986d121da1a0400a81a11586019453c4025809a024c91a800d003a0152009c08702822942003ca4b000e2b6a006c01d009a024c016803300260214012800d005200646b3802b03bd00a60268093006600b40098025001a0064a47804d0026024c287802d010a00cc012800d0a2200a41f5803900320874000816f030604cc18681e1194900a60268093005a00cc0098025001a00a401cc41d003100a60268093005a) (q (ReplayFast.packedGroup 2 0x184c0068ca4800b0004004800300222d2c5d28cff0016004c028806d0c720eac01d8d2501760f24007800501b21b5440a8d8b047e496487c88f5055e094c0af822f002a343a009c0010012000c6928cff174a00445a58d2304be108c0928c448017000400483ad006e01ec6918c7f22b2039c1e0881521f2) (ReplayFast.packedGroup 1 0x66001c0008009000633fc5d280111696002c6928013000a31fc82b8823101a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37341 : (runProg 6 (evenMask 217) (s37341,get4 s37341 0) p37341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h40 h60 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7319 u64 64),(R u1 Z3 1)⟩,⟨Z959,Z4620,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3647,(R Z7617 u64 64),(R u12 Z146 12)⟩,⟨Z1167,(R Z4800 u72 72),Z1167,Z1167⟩,⟨(R Z1867 u104 104),(R (R Z5584 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2654 u60 60),Z6584,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3935,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,Z5089,Z1350,Z1350⟩,⟨(R u106 Z2165 106),Z5812,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2831,Z6807,Z2831,Z2831⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4251,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6068,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),Z7055,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7491,(R u65 Z30 65)⟩,⟨Z999,Z4716,Z999,Z999⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R Z6458 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R Z7684 u24 24) u64 64),(R u65 Z232 65)⟩,⟨Z1193,(R Z4834 u72 72),Z1193,Z1193⟩,⟨(R u40 Z1937 40),Z5645,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2734,Z6660,Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4035 u72 72),Z455,Z455⟩,⟨Z1376,Z5123,Z1376,Z1376⟩,⟨(R u106 Z2185 106),Z5868,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2877,Z6841,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z710 80),Z4332,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6178,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z7093,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,Z7513,(R u65 Z63 65)⟩,⟨Z1091,(R Z4755 u72 72),Z1091,Z1091⟩,⟨(R u40 Z1819 40),Z5501,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2557 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z268,Z3795,Z7749,Z268⟩,⟨(R u29 Z1261 29),(R Z4872 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2019 103),(R (R Z5695 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,(R Z6712 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z519 12),Z4150,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1400,Z5179,Z1400,Z1400⟩,⟨Z2224,(R Z5982 u24 24),Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R Z6877 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R (R Z4458 u60 60) u124 124),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u29 Z1567 29),(R Z5330 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z6242,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3260,Z7158,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7548,(R u1 Z100 1)⟩,⟨Z1133,(R Z4780 u72 72),Z1133,Z1133⟩,⟨(R u40 Z1835 40),(R (R Z5548 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2605 113),Z6544,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z302,Z3857,Z7835,Z302⟩,⟨Z1323,(R Z5057 u84 84),Z1323,Z1323⟩,⟨(R u40 Z2046 40),(R (R Z5780 u60 60) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2802,Z6758,Z2802,Z2802⟩⟩,⟨⟨(R Z563 u76 76),Z4200,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5204 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6020,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z2999,Z6955,Z2999,Z2999⟩⟩,⟨⟨Z907,(R (R Z4578 u60 60) u124 124),Z907,Z907⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u80 Z2474 80),Z6360,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3323,(R Z7231 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R Z7336 u24 24),(R u1 Z18 1)⟩,⟨Z980,(R (R Z4683 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1734 u42 42),(R Z5417 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z164,Z3689,(R Z7633 u24 24),Z164⟩,⟨(R Z1172 u24 24),(R Z4808 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1894 u39 39),(R (R Z5595 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6598 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u40 Z360 40),(R Z3983 u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨(R u106 Z2172 106),(R (R Z5854 u60 60) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2840,(R Z6818 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4274 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6096,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7059,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7496,Z35⟩,⟨Z1009,(R (R Z4723 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1788 u39 39),Z5475,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6470 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3758,(R Z7696 u64 64),Z247⟩,⟨Z1197,(R Z4840 u72 72),Z1197,Z1197⟩,⟨Z1957,(R (R Z5650 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2749,Z6674,Z2749,Z2749⟩⟩,⟨⟨Z491,(R (R (R Z4040 u60 60) u72 72) u124 124),Z491,Z491⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨Z2189,Z5935,Z2189,Z2189⟩,⟨(R Z2887 u104 104),(R Z6847 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z724,(R (R Z4360 u60 60) u124 124),Z724,Z724⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5310 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2357 109),(R Z6188 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R Z7106 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R Z7521 u64 64),(R u65 Z67 65)⟩,⟨Z1114,(R Z4764 u72 72),Z1114,Z1114⟩,⟨(R u40 Z1823 40),(R (R Z5506 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2577 49),Z6510,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3813,(R Z7762 u64 64),Z283⟩,⟨(R u93 Z1287 93),(R Z4890 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2023 103),Z5701,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2777,Z6720,Z2777,Z2777⟩⟩,⟨⟨Z531,Z4170,Z531,Z531⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨Z2946,(R Z6889 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4474,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5342 u84 84),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6256,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u96 Z3294 96),(R Z7169 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7552,(R u1 Z104 1)⟩,⟨Z1139,(R (R Z4784 u72 72) u84 84),Z1139,Z1139⟩,⟨Z1846,(R (R Z5556 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6552,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z314,Z3873,(R Z7851 u64 64),Z314⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨(R u40 Z2050 40),Z5785,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u103 Z2816 103),Z6769,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z569 12),Z4219,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2279 106),(R Z6028 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3018,(R Z6959 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z929,Z4584,Z929,Z929⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5386 u84 84),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u49 Z2490 49),Z6378,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R Z7352 u64 64),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z4691,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u106 Z1749 106),Z5426,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3703,(R (R Z7642 u24 24) u64 64),(R (R Z191 u76 76) u84 84)⟩,⟨Z1179,(R Z4812 u72 72),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5622 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6634,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3998 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5106,Z1359,Z1359⟩,⟨(R u106 Z2177 106),Z5859,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u40 Z2852 40),(R Z6825 u24 24),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4296 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5281,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z6122 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7082,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7503 u24 24),(R u1 Z39 1)⟩,⟨(R Z1015 u24 24),(R (R Z4728 u60 60) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1798 103),Z5479,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),(R Z6478 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z3763,(R Z7722 u64 64),Z255⟩,⟨(R u96 Z1229 96),(R Z4848 u72 72),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1971 u104 104),Z5667,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2757,Z6684,Z2757,Z2757⟩⟩,⟨⟨(R u106 Z503 106),(R Z4047 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1389,(R (R Z5154 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2205,Z5958,Z2205,Z2205⟩,⟨(R Z2891 u104 104),(R Z6855 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4410 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5314 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6210,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3233 u64 64),(R Z7116 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7527,(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),(R (R Z4768 u72 72) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1827,Z5515,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6518,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3829,Z7789,Z293⟩,⟨Z1304,(R Z4896 u72 72),Z1304,Z1304⟩,⟨(R (R u103 Z2027 103) u104 104),Z5757,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2781,Z6734,Z2781,Z2781⟩⟩,⟨⟨Z555,(R (R Z4179 u60 60) u124 124),Z555,Z555⟩,⟨Z1409,(R (R Z5190 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨(R u106 Z2978 106),Z6918,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4507,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5358 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6286,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u96 Z3306 96),(R Z7203 u24 24),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7567 u24 24),(R u65 Z118 65)⟩,⟨Z1144,(R (R Z4790 u72 72) u84 84),Z1144,Z1144⟩,⟨Z1853,Z5573,Z1853,Z1853⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R Z324 u39 39),Z3878,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1341,(R Z5076 u84 84),Z1341,Z1341⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5802,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨Z2820,(R Z6778 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z579 12),Z4239,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1476 29),Z5220,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2300 45),Z6038,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3041,(R (R Z6981 u24 24) u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z933 u84 84),Z4601,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5403 u84 84),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u49 Z2494 49),Z6392,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,Z7309,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7390,(R u65 Z26 65)⟩,⟨Z992,(R (R Z4699 u60 60) u124 124),Z992,Z992⟩,⟨(R u106 Z1753 106),(R (R Z5440 u60 60) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2521 113),(R Z6451 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z218,Z3724,(R (R Z7672 u24 24) u64 64),Z218⟩,⟨Z1186,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1186,Z1186⟩,⟨(R u40 Z1927 40),(R (R Z5640 u60 60) u124 124),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2714 113),(R Z6651 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨(R u106 Z2181 106),Z5864,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2870,Z6833,Z2870,Z2870⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨(R Z3181 u64 64),Z7086,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7509 u24 24),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4751 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),(R (R Z5496 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R Z6486 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3771,Z7734,Z261⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4866 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1975,(R (R Z5677 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2769,Z6694,Z2769,Z2769⟩⟩,⟨⟨Z512,(R Z4126 u84 84),Z512,Z512⟩,⟨Z1393,Z5161,Z1393,Z1393⟩,⟨Z2215,Z5968,Z2215,Z2215⟩,⟨(R u49 Z2901 49),Z6869,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z758 80),Z4420,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,(R Z5321 u84 84),Z1553,Z1553⟩,⟨Z2382,Z6220,Z2382,Z2382⟩,⟨Z3242,Z7123,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z7533,(R u1 Z90 1)⟩,⟨Z1127,(R Z4772 u72 72),Z1127,Z1127⟩,⟨(R u40 Z1831 40),Z5523,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2591 49),(R Z6532 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3847,Z7825,(R Z297 u72 72)⟩,⟨Z1315,(R Z4900 u72 72),Z1315,Z1315⟩,⟨(R u40 Z2042 40),Z5774,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2785,Z6742,Z2785,Z2785⟩⟩,⟨⟨(R Z559 u76 76),Z4188,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1413,(R Z5195 u84 84),Z1413,Z1413⟩,⟨Z2247,Z6010,Z2247,Z2247⟩,⟨Z2990,Z6949,Z2990,Z2990⟩⟩,⟨⟨Z894,Z4567,Z894,Z894⟩,⟨(R u93 Z1595 93),(R Z5362 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,⟨Z3318,Z7209,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R (R Z7577 u24 24) u64 64),(R u65 Z128 65)⟩,⟨Z1148,(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),Z1148,Z1148⟩,⟨Z1860,(R (R Z5578 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2649 u60 60),Z6574,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3882,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1345,(R Z5083 u84 84),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5808 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2827 103),Z6800,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4244 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5238,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),(R Z6054 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,(R Z7030 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z942,(R (R Z4612 u60 60) u124 124),Z942,Z942⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5407 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6404 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z7320 u24 24),(R u1 Z4 1)⟩,⟨Z960,Z4679,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3649,Z7618,(R u12 Z158 12)⟩,⟨(R Z1169 u24 24),(R Z4801 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1868,(R (R Z5585 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2660,Z6588,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u72 72),(R Z3978 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1352,Z5090,Z1352,Z1352⟩,⟨(R u106 Z2166 106),(R (R Z5814 u60 60) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2832 103),Z6812,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨(R u93 Z1490 93),Z5249,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6080,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u124 124),(R Z7056 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7492,(R u65 Z31 65)⟩,⟨Z1003,Z4719,Z1003,Z1003⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6460 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R Z7686 u24 24) u64 64),(R u65 Z233 65)⟩,⟨Z1194,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1194,Z1194⟩,⟨(R u40 Z1940 40),Z5646,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2742,Z6664,Z2742,Z2742⟩⟩,⟨⟨Z459,(R Z4036 u72 72),Z459,Z459⟩,⟨Z1380,(R (R Z5124 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u106 Z2186 106),(R (R Z5869 u60 60) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2879,Z6842,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z712 80),Z4334,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1510 29),Z5306,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6180,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,(R Z7094 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z7515,(R u65 Z64 65)⟩,⟨Z1095,(R Z4756 u72 72),Z1095,Z1095⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z6496,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z269,Z3797,(R Z7753 u64 64),Z269⟩,⟨Z1278,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1278,Z1278⟩,⟨(R u103 Z2020 103),Z5698,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2774,Z6713,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z522 12),Z4151,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1401,(R (R Z5180 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2225,(R Z5984 u24 24),Z2225,Z2225⟩,⟨(R u113 Z2934 113),Z6884,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R (R Z4459 u60 60) u124 124),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u29 Z1568 29),(R Z5335 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R Z6246 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3261,(R Z7162 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7549,(R u1 Z101 1)⟩,⟨Z1134,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1134,Z1134⟩,⟨(R u40 Z1836 40),Z5553,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z303,Z3861,Z7844,Z303⟩,⟨Z1327,Z5064,Z1327,Z1327⟩,⟨(R u40 Z2047 40),Z5782,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2805,(R Z6763 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z564,Z4203,Z564,Z564⟩,⟨(R u96 Z1440 96),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u106 Z2269 106),Z6022,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3011,Z6956,Z3011,Z3011⟩⟩,⟨⟨Z908,(R (R Z4579 u60 60) u124 124),Z908,Z908⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5380 u84 84),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u80 Z2477 80),Z6362,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3325,(R (R Z7237 u24 24) u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7342 u24 24) u64 64),(R u65 Z19 65)⟩,⟨Z981,(R (R Z4684 u60 60) u124 124),Z981,Z981⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3690,(R Z7636 u24 24),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1173 u24 24),(R Z4809 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5614 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2677 u84 84),(R Z6600 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u40 Z366 40),(R Z3984 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1356,(R (R Z5099 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u106 Z2174 106),Z5855,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2841,(R Z6822 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4276 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5271,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R Z6098 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7061,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨(R Z1010 u24 24),(R (R Z4724 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1789,Z5476,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6472 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3759,Z7698,Z249⟩,⟨Z1198,(R Z4843 u72 72),Z1198,Z1198⟩,⟨Z1967,(R (R Z5651 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2750,Z6676,Z2750,Z2750⟩⟩,⟨⟨(R u106 Z492 106),(R Z4042 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1384,Z5133,Z1384,Z1384⟩,⟨Z2197,(R Z5950 u64 64),Z2197,Z2197⟩,⟨Z2888,Z6849,Z2888,Z2888⟩⟩,⟨⟨(R Z745 u16 16),Z4364,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5311 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2358 109),Z6190,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R Z7107 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7522,(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z4765 u60 60) u72 72) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1824 40),(R (R Z5507 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2578 49),Z6512,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3818,Z7776,Z290⟩,⟨(R u93 Z1292 93),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5702 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2778,Z6721,Z2778,Z2778⟩⟩,⟨⟨Z550,Z4172,Z550,Z550⟩,⟨Z1406,(R (R Z5187 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2236,Z5992,Z2236,Z2236⟩,⟨Z2953,Z6890,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4479,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5347 u84 84),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2411 109),Z6270,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u96 Z3299 96),Z7174,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z4785 u72 72) u84 84),Z1140,Z1140⟩,⟨Z1847,Z5557,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z3874,Z321,Z321⟩,⟨Z1335,(R Z5073 u84 84),Z1335,Z1335⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z5786 u60 60) u124 124),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2817,Z6770,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z573 12),Z4220,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1472 29),Z5216,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6030,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),(R Z6971 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4587,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u49 Z2491 49),Z6380,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3331,Z7285,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7356,(R u65 Z23 65)⟩,⟨(R Z986 u84 84),Z4692,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R (R Z5428 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R Z6448 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3718,(R Z7645 u24 24),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1180,(R Z4814 u72 72),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5623,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6636,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4011 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨(R u106 Z2178 106),(R (R Z5860 u60 60) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6828 u24 24) u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z671,(R Z4298 u84 84),Z671,Z671⟩,⟨(R u93 Z1498 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z6124 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7083 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7505 u24 24),(R u1 Z40 1)⟩,⟨Z1042,Z4730,Z1042,Z1042⟩,⟨Z1799,Z5480,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z6480 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3764,Z7725,Z256⟩,⟨Z1231,(R Z4859 u72 72),Z1231,Z1231⟩,⟨(R Z1972 u104 104),(R (R Z5669 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2762,(R Z6686 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u106 Z504 106),(R Z4048 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1390,Z5155,Z1390,Z1390⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R Z2892 u104 104),Z6863,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u80 Z755 80),Z4415,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z5315 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z6212,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),(R (R Z7117 u24 24) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3559,Z7529,Z87⟩,⟨(R Z1121 u24 24),(R Z4769 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z7790 u64 64),(R Z294 u72 72)⟩,⟨Z1307,(R Z4897 u72 72),Z1307,Z1307⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5758 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2782,Z6735,Z2782,Z2782⟩⟩,⟨⟨Z556,(R (R Z4180 u60 60) u124 124),Z556,Z556⟩,⟨Z1410,(R (R Z5191 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨Z2979,Z6946,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4511,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5359 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6290 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u96 Z3310 96),Z7204,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R Z7568 u24 24),(R u65 Z125 65)⟩,⟨Z1145,(R (R Z4793 u72 72) u84 84),Z1145,Z1145⟩,⟨Z1854,(R (R Z5574 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2640,(R Z6566 u64 64),Z2640,Z2640⟩⟩,⟨⟨(R Z325 u39 39),Z3879,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1342,(R Z5078 u84 84),Z1342,Z1342⟩,⟨(R Z2107 u42 42),Z5803,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2821 103),Z6793,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4240,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),Z5226,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6046,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3042,(R Z6991 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z934,Z4607,Z934,Z934⟩,⟨(R u96 Z1654 96),(R Z5404 u84 84),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2497 49),(R Z6400 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,Z7310,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R Z7397 u64 64),(R u65 Z27 65)⟩,⟨Z993,(R (R Z4700 u60 60) u124 124),Z993,Z993⟩,⟨(R u106 Z1755 106),Z5441,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2522,(R Z6452 u24 24),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R (R Z7677 u24 24) u64 64),(R u65 Z221 65)⟩,⟨Z1187,(R Z4824 u72 72),Z1187,Z1187⟩,⟨(R u40 Z1928 40),Z5641,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2719 113),(R Z6652 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4027 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨(R u106 Z2182 106),Z5865,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2871,Z6834,Z2871,Z2871⟩⟩,⟨⟨(R Z695 u16 16),(R Z4306 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3182 u64 64),Z7088,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z7510 u24 24),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R Z4752 u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5497,Z1811,Z1811⟩,⟨(R u113 Z2554 113),(R Z6488 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3773,Z7735,Z262⟩,⟨Z1254,(R Z4867 u72 72),Z1254,Z1254⟩,⟨(R Z1976 u104 104),Z5678,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2770,Z6696,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z513 12),Z4132,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1394,(R (R Z5162 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R u113 Z2921 113),Z6872,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z767,Z4435,Z767,Z767⟩,⟨(R u29 Z1564 29),(R Z5322 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z6224,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3243,Z7126,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7535,(R u1 Z91 1)⟩,⟨Z1128,(R Z4774 u72 72),Z1128,Z1128⟩,⟨Z1832,Z5526,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6534,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z3848,(R Z7832 u64 64),Z298⟩,⟨Z1316,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1316,Z1316⟩,⟨(R u40 Z2043 40),Z5775,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2786,(R Z6747 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z560 u76 76),(R Z4191 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1415,(R Z5198 u84 84),Z1415,Z1415⟩,⟨(R u12 Z2249 12),Z6012,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2991 106),Z6950,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z900,Z4568,Z900,Z900⟩,⟨(R u96 Z1637 96),(R Z5373 u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6354 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,(R Z7214 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7582,(R u65 Z129 65)⟩,⟨Z1160,(R (R Z4797 u72 72) u84 84),Z1160,Z1160⟩,⟨Z1864,Z5579,Z1864,Z1864⟩,⟨Z2651,Z6576,Z2651,Z2651⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1347,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z5809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,Z6801,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4246,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R Z6056 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),Z7039,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z943,Z4615,Z943,Z943⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5408 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3366,Z7315,Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7331 u64 64),(R u1 Z8 1)⟩,⟨Z962,Z4680,Z962,Z962⟩,⟨Z1712,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3651,(R Z7622 u64 64),(R u12 Z159 12)⟩,⟨(R Z1170 u24 24),(R Z4803 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u104 104),Z5589,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z6592,Z2666,Z2666⟩⟩,⟨⟨Z354,(R Z3979 u72 72),Z354,Z354⟩,⟨Z1353,Z5093,Z1353,Z1353⟩,⟨(R u106 Z2170 106),(R (R Z5815 u60 60) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u103 Z2833 103),Z6813,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4254 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5252,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6082,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,Z7057,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z7494,(R u65 Z32 65)⟩,⟨Z1004,Z4720,Z1004,Z1004⟩,⟨(R Z1786 u39 39),Z5468,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),(R Z6466 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,Z7690,(R u65 Z239 65)⟩,⟨Z1195,(R Z4836 u72 72),Z1195,Z1195⟩,⟨Z1943,(R (R Z5647 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2744,Z6668,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1381,Z5125,Z1381,Z1381⟩,⟨(R u106 Z2187 106),(R (R Z5870 u60 60) u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2881,Z6843,Z2881,Z2881⟩⟩,⟨⟨Z715,Z4336,Z715,Z715⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5307 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2339 45),Z6182,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,(R Z7095 u24 24),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7516,(R u65 Z65 65)⟩,⟨Z1101,(R Z4758 u72 72),Z1101,Z1101⟩,⟨Z1821,(R (R Z5503 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2575,Z6500,Z2575,Z2575⟩⟩,⟨⟨Z281,Z3799,Z7757,Z281⟩,⟨(R u93 Z1281 93),(R Z4874 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2021 103),(R (R Z5699 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2775,Z6717,Z2775,Z2775⟩⟩,⟨⟨Z524,Z4152,Z524,Z524⟩,⟨Z1402,Z5183,Z1402,Z1402⟩,⟨Z2231,Z5986,Z2231,Z2231⟩,⟨(R u113 Z2939 113),Z6885,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4463,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5338 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),(R Z6248 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,Z7550,(R u1 Z102 1)⟩,⟨Z1137,(R Z4782 u72 72),Z1137,Z1137⟩,⟨(R u40 Z1837 40),Z5554,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z306,Z3866,Z7846,Z306⟩,⟨Z1328,Z5068,Z1328,Z1328⟩,⟨(R u40 Z2048 40),(R (R Z5783 u60 60) u124 124),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2810 u39 39),(R Z6767 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z567 12),Z4214,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5206 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2270 106),Z6024,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3015,Z6957,Z3015,Z3015⟩⟩,⟨⟨Z926,(R (R Z4580 u60 60) u124 124),Z926,Z926⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5381 u84 84),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u80 Z2480 80),Z6364,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3326,(R Z7247 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z7343,(R u65 Z20 65)⟩,⟨(R Z983 u84 84),Z4687,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1736 u42 42),Z5422,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3691,(R Z7637 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨Z1175,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z5620,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6630,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3992 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1357,Z5101,Z1357,Z1357⟩,⟨(R u106 Z2175 106),Z5856,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u40 Z2843 40),(R Z6823 u24 24),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4280 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z6100 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7062,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R Z7501 u24 24),(R u1 Z37 1)⟩,⟨(R Z1011 u24 24),(R (R Z4726 u60 60) u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z1796 103),Z5477,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),(R Z6474 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z250,Z3760,(R Z7717 u64 64),Z250⟩,⟨Z1199,(R Z4845 u72 72),Z1199,Z1199⟩,⟨Z1968,Z5652,Z1968,Z1968⟩,⟨Z2752,Z6680,Z2752,Z2752⟩⟩,⟨⟨(R u106 Z495 106),(R Z4043 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1385,(R (R Z5135 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨(R Z2889 u104 104),Z6850,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z746 u16 16),Z4368,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5312,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6192,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3228,(R Z7111 u24 24),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7524,(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),(R Z4766 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1825 40),Z5508,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2579 49),Z6514,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3821,Z7777,Z291⟩,⟨(R u93 Z1293 93),(R Z4894 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5705 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2779,Z6726,Z2779,Z2779⟩⟩,⟨⟨Z551,Z4176,Z551,Z551⟩,⟨Z1407,Z5188,Z1407,Z1407⟩,⟨Z2237,Z5994,Z2237,Z2237⟩,⟨Z2964,Z6903,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4502 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5350 u84 84),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6272,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u96 Z3300 96),(R Z7176 u24 24),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7559,(R u65 Z116 65)⟩,⟨Z1142,(R (R Z4787 u72 72) u84 84),Z1142,Z1142⟩,⟨Z1848,Z5558,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6556,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3875,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1336,(R Z5074 u84 84),Z1336,Z1336⟩,⟨(R u40 (R Z2052 u39 39) 40),(R (R Z5787 u60 60) u124 124),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2818,Z6773,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z574 12),Z4231,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),Z5217,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6032,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R Z6975 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R Z931 u84 84),Z4588,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u96 Z1650 96),(R Z5388 u84 84),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2492 49),Z6382,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z7307,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7361 u64 64),(R u65 Z24 65)⟩,⟨Z988,(R (R Z4697 u60 60) u124 124),Z988,Z988⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z6449 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3719,(R Z7667 u24 24),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1181,(R Z4821 u72 72),Z1181,Z1181⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4012 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1362,Z5111,Z1362,Z1362⟩,⟨(R u106 Z2179 106),(R (R Z5861 u60 60) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2867,Z6829,Z2867,Z2867⟩⟩,⟨⟨(R Z692 u16 16),(R Z4300 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6127,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3179 u64 64),Z7084,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7506 u24 24),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4731,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6482 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z259,Z3765,(R Z7726 u64 64),Z259⟩,⟨(R u96 Z1236 96),(R Z4864 u72 72),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1973 u104 104),Z5675,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2763,(R Z6688 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u106 Z505 106),Z4122,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1391,Z5159,Z1391,Z1391⟩,⟨Z2211,Z5962,Z2211,Z2211⟩,⟨Z2893,Z6864,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z756 80),Z4416,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),(R Z5317 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z6214,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u64 64),Z7118,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7530 u64 64),Z88⟩,⟨Z1122,(R Z4770 u72 72),Z1122,Z1122⟩,⟨(R u40 Z1829 40),(R (R Z5518 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2589 49),Z6524,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3842,Z7818,(R Z295 u72 72)⟩,⟨Z1309,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z5759,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2783,(R Z6736 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z557,Z4184,Z557,Z557⟩,⟨Z1411,(R Z5193 u84 84),Z1411,Z1411⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R u106 Z2982 106),(R Z6947 u24 24),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4555,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6292 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3311 u124 124),Z7205,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7571 u24 24),(R u65 Z126 65)⟩,⟨Z1146,(R (R Z4794 u72 72) u84 84),Z1146,Z1146⟩,⟨Z1858,Z5575,Z1858,Z1858⟩,⟨Z2644,(R Z6567 u64 64),Z2644,Z2644⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1343,(R Z5079 u84 84),Z1343,Z1343⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5804 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2822,(R Z6794 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4242 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1483 29),Z5230,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),Z6048,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3043,(R Z7021 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),(R Z6401 u24 24),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3352,Z7311,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7489 u24 24),(R u65 Z28 65)⟩,⟨Z997,Z4701,Z997,Z997⟩,⟨(R u106 Z1756 106),Z5445,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2523 49),(R Z6454 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7680 u24 24),(R u65 Z226 65)⟩,⟨Z1190,(R Z4825 u72 72),Z1190,Z1190⟩,⟨(R u40 Z1935 40),Z5643,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4028 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z5118,Z1374,Z1374⟩,⟨(R u106 Z2183 106),(R (R Z5866 u60 60) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2873,(R Z6838 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z696,Z4316,Z696,Z696⟩,⟨(R u29 Z1507 29),Z5303,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6152,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z7089,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R (R Z7511 u24 24) u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4753 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5499,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z6489 u24 24) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3793,(R Z7740 u64 64),Z263⟩,⟨(R u29 Z1255 29),(R Z4870 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),Z5693,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2771,(R Z6700 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z517 12),Z4135,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1395,Z5163,Z1395,Z1395⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R Z6873 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z776,Z4449,Z776,Z776⟩,⟨(R u29 Z1565 29),(R Z5325 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),(R Z6232 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,(R Z7127 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7546,(R u1 Z92 1)⟩,⟨Z1131,(R Z4775 u72 72),Z1131,Z1131⟩,⟨Z1833,Z5527,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3850,Z7833,(R Z299 u72 72)⟩,⟨Z1321,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1321,Z1321⟩,⟨(R u40 Z2044 40),(R (R Z5776 u60 60) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2787,Z6750,Z2787,Z2787⟩⟩,⟨⟨(R Z561 u76 76),Z4195,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5199 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2251 12),Z6016,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z2992 106),Z6952,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z901,Z4575,Z901,Z901⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5377 u84 84),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u80 Z2468 80),(R Z6356 u24 24),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,(R Z7215 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7583,(R u65 Z130 65)⟩,⟨Z1164,(R (R Z4798 u72 72) u84 84),Z1164,Z1164⟩,⟨(R Z1865 u104 104),Z5580,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2652 u60 60),Z6580,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3884,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,(R Z5086 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),(R Z6805 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4247,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6060,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7042,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z957,Z4616,Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6408,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z7316,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3392,(R Z7332 u24 24),(R u1 Z11 1)⟩,⟨Z979,(R (R Z4682 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1733 u42 42),(R (R (R Z5416 u60 60) u84 84) u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3665,Z7625,(R u12 Z161 12)⟩,⟨(R Z1171 u24 24),(R Z4804 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1870 u104 104),Z5593,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),Z6596,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u40 Z357 40),(R Z3980 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨(R u106 Z2171 106),Z5853,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2835,(R Z6817 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4262 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6084,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7058,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7495,(R u65 Z34 65)⟩,⟨Z1005,(R (R Z4722 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1787 u39 39),(R (R Z5470 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6468 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3756,Z7691,Z244⟩,⟨Z1196,(R Z4837 u72 72),Z1196,Z1196⟩,⟨Z1956,Z5649,Z1956,Z1956⟩,⟨Z2748,(R Z6672 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1382,Z5126,Z1382,Z1382⟩,⟨(R u106 Z2188 106),(R (R Z5872 u60 60) u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2884,Z6846,Z2884,Z2884⟩⟩,⟨⟨Z722,(R (R Z4358 u60 60) u124 124),Z722,Z722⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5309,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6186 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3208,Z7096,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7517,(R u65 Z66 65)⟩,⟨Z1112,(R Z4763 u72 72),Z1112,Z1112⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6506,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3800,Z7761,Z282⟩,⟨(R u93 Z1286 93),(R Z4875 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2022 103),Z5700,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2776,(R Z6719 u24 24),Z2776,Z2776⟩⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,⟨Z1403,(R (R Z5184 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2234,Z5988,Z2234,Z2234⟩,⟨Z2942,Z6887,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4467,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5339 u84 84),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2409 109),Z6250,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3292,(R Z7166 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R Z7551 u64 64),(R u1 Z103 1)⟩,⟨Z1138,(R Z4783 u72 72),Z1138,Z1138⟩,⟨Z1838,Z5555,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6550,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z3868,(R Z7848 u64 64),Z308⟩,⟨Z1329,(R (R Z5070 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u40 Z2049 40),Z5784,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2815,Z6768,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z568 12),Z4215,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1468 29),(R Z5207 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R Z6026 u64 64),Z2273,Z2273⟩,⟨Z3016,(R Z6958 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z927,Z4583,Z927,Z927⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5385 u84 84),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2482 u104 104),Z6374,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3327,(R Z7277 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7351,(R u65 Z21 65)⟩,⟨(R Z984 u84 84),Z4688,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1737 u42 42),Z5425,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3697,(R Z7638 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1178,(R Z4811 u72 72),Z1178,Z1178⟩,⟨(R u109 Z1906 109),Z5621,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6632,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z406,(R Z3996 u72 72),Z406,Z406⟩,⟨Z1358,Z5102,Z1358,Z1358⟩,⟨(R u106 Z2176 106),(R (R Z5857 u60 60) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u40 Z2846 40),(R Z6824 u24 24),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5280,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7067 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z7502 u24 24),(R u1 Z38 1)⟩,⟨(R Z1012 u24 24),(R (R Z4727 u60 60) u124 124),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u103 Z1797 103),(R (R Z5478 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),(R Z6476 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3762,Z7718,Z251⟩,⟨Z1200,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1200,Z1200⟩,⟨Z1969,Z5666,Z1969,Z1969⟩,⟨Z2754,Z6682,Z2754,Z2754⟩⟩,⟨⟨Z502,(R Z4044 u72 72),Z502,Z502⟩,⟨Z1388,Z5153,Z1388,Z1388⟩,⟨Z2199,Z5956,Z2199,Z2199⟩,⟨(R Z2890 u104 104),Z6851,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z747 u16 16),Z4388,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5313 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6196,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3232 u64 64),(R Z7112 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7525,(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),(R Z4767 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1826,Z5512,Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6516,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3823,(R Z7781 u64 64),Z292⟩,⟨(R u93 Z1299 93),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5707,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2780,Z6732,Z2780,Z2780⟩⟩,⟨⟨Z554,(R (R Z4178 u60 60) u124 124),Z554,Z554⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨Z2238,Z5996,Z2238,Z2238⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6905 u24 24),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4503 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5353 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6274,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u96 Z3305 96),(R Z7187 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7560 u64 64),(R u65 Z117 65)⟩,⟨Z1143,(R (R Z4789 u72 72) u84 84),Z1143,Z1143⟩,⟨Z1852,Z5572,Z1852,Z1852⟩,⟨Z2626,Z6560,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u39 39),Z3877,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,(R Z5075 u84 84),Z1337,Z1337⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5788,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u103 Z2819 103),Z6777,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4236,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1475 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z6036,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,(R Z6977 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R Z932 u84 84),Z4599,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5389 u84 84),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u49 Z2493 49),Z6386,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3335,(R Z7308 u24 24),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7382 u64 64),(R u65 Z25 65)⟩,⟨Z991,(R (R Z4698 u60 60) u124 124),Z991,Z991⟩,⟨(R u106 Z1752 106),Z5438,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2520 113),(R Z6450 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R Z7668 u24 24),(R u1 Z195 1)⟩,⟨Z1184,(R Z4822 u72 72),Z1184,Z1184⟩,⟨(R u40 Z1925 40),Z5639,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2713 113),Z6640,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4015 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z5112 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u106 Z2180 106),(R (R Z5863 u60 60) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2868,Z6832,Z2868,Z2868⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5284,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6132,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3180 u64 64),Z7085,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7508 u24 24),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4732,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),Z5495,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R Z6484 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z260,Z3769,(R Z7729 u64 64),Z260⟩,⟨(R u96 Z1242 96),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1974 u104 104),Z5676,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,Z6690,Z2764,Z2764⟩⟩,⟨⟨(R Z506 u76 76),Z4124,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1392,Z5160,Z1392,Z1392⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨(R u49 Z2895 49),(R Z6868 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z757 80),Z4419,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),(R Z5318 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6216,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3237,Z7122,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z7532,(R u1 Z89 1)⟩,⟨Z1124,(R Z4771 u72 72),Z1124,Z1124⟩,⟨(R u40 Z1830 40),Z5519,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2590 49),(R Z6530 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3845,(R Z7822 u64 64),(R Z296 u72 72)⟩,⟨Z1311,(R Z4899 u72 72),Z1311,Z1311⟩,⟨(R u40 Z2041 40),Z5760,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2784,Z6737,Z2784,Z2784⟩⟩,⟨⟨Z558,Z4186,Z558,Z558⟩,⟨Z1412,(R Z5194 u84 84),Z1412,Z1412⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R u106 Z2989 106),Z6948,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨(R u93 Z1594 93),(R Z5361 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z6350,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7572 u24 24),(R u65 Z127 65)⟩,⟨Z1147,(R (R Z4795 u72 72) u84 84),Z1147,Z1147⟩,⟨Z1859,Z5577,Z1859,Z1859⟩,⟨Z2647,(R Z6568 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1344,(R Z5082 u84 84),Z1344,Z1344⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5807,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2823 103),Z6795,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4243 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1484 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z6052,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,Z7029,Z3044,Z3044⟩⟩,⟨⟨Z941,(R (R Z4611 u60 60) u124 124),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5406 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6402 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3357,Z7313,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3458,Z7490,(R u65 Z29 65)⟩,⟨Z998,(R (R Z4712 u60 60) u124 124),Z998,Z998⟩,⟨(R u106 Z1758 106),Z5449,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2524 49),(R Z6456 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R Z7681 u24 24) u64 64),(R u65 Z227 65)⟩,⟨Z1192,(R Z4833 u72 72),Z1192,Z1192⟩,⟨(R u40 Z1936 40),(R (R Z5644 u60 60) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5122,Z1375,Z1375⟩,⟨(R u106 Z2184 106),(R (R Z5867 u60 60) u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2875,Z6839,Z2875,Z2875⟩⟩,⟨⟨(R u80 Z708 80),Z4330,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z6168 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3195,Z7091,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3509,Z7512,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z4754 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R (R Z5500 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3794,Z7748,Z267⟩,⟨(R u29 Z1260 29),(R Z4871 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R Z6708 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z518 12),Z4136,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1396,Z5164,Z1396,Z1396⟩,⟨Z2223,Z5980,Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z6876,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4451,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u29 Z1566 29),(R Z5326 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z6238,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3259,(R Z7157 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7547,(R u1 Z99 1)⟩,⟨Z1132,(R Z4779 u72 72),Z1132,Z1132⟩,⟨Z1834,(R (R Z5529 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6542,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3854,Z7834,Z300⟩,⟨Z1322,(R Z4903 u72 72),Z1322,Z1322⟩,⟨(R u40 Z2045 40),Z5778,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2796,Z6753,Z2796,Z2796⟩⟩,⟨⟨(R Z562 u76 76),Z4196,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5203 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2260 12),Z6018,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2994 u124 124),Z6953,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z906,Z4576,Z906,Z906⟩,⟨(R u96 Z1639 96),(R Z5378 u84 84),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u80 Z2471 80),Z6358,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3321,(R Z7227 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z7587 u64 64),Z141⟩,⟨Z1165,(R Z4799 u72 72),Z1165,Z1165⟩,⟨(R Z1866 u104 104),(R (R Z5581 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2653 u60 60),Z6582,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,(R Z5087 u84 84),Z1349,Z1349⟩,⟨(R u106 Z2164 106),(R (R Z5811 u60 60) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2830 103),(R Z6806 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4248,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5245,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),Z7054,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z958,Z4619,Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7318,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37341 ok37341)
