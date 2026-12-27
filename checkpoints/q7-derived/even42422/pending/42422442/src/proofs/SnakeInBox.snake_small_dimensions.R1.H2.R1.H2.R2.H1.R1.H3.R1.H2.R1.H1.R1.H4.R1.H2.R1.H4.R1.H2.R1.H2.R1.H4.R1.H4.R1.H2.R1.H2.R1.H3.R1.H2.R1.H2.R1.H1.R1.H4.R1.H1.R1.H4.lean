import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 9076734915458884042774) (lf 57349)) (node (lf 57727112224777) (lf 1080987068958376032) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663))) (node (node (lf 22541129293831) (lf 3244363) (lf 7674728341350577111096) (lf 22541129293831)) (node (lf 1966254) (lf 17046683664) (lf 1966254) (lf 1966254)) (node (lf 8707854109071898132676) (lf 9371900862525073948744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 8707538817509052563464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080250851336) (lf 109955994902544) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968320663) (lf 900814488306286632) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1130531058946473992) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566579) (lf 8560117989505461846028) (lf 8389566579) (lf 8389566579))) (node (node (lf 4093812749) (lf 12214362166) (lf 4093812749) (lf 4093812749)) (node (lf 8523341879) (lf 112161729380396) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 891797948437413910) (lf 14967038111) (lf 14967038111)) (node (lf 16980549821) (lf 6124994653782087483412) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335435) (lf 3326245) (lf 7305739405685070168100) (lf 1335435)) (node (lf 1417261) (lf 98959536488464) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161833) (lf 1130538759688732742) (lf 7584161833) (lf 7584161833))) (node (node (lf 2885787659) (lf 3408225) (lf 9003056044246666379320) (lf 2885787659)) (node (lf 31339638464533) (lf 94568603549726) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 9371909871923351961676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 7674674271766769500168) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704687637) (lf 810737553727979550) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 1008906378532012072) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 936833944040112140) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 9003074034455920082956) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1835166) (lf 918844288233209928) (lf 1835166) (lf 1835166)) (node (lf 175926223011896) (lf 8264952088618760306734) (lf 175926223011896) (lf 175926223011896)) (node (lf 843811) (lf 1130517866685792292) (lf 843811) (lf 843811)) (node (lf 17114833137) (lf 7305739396888977145876) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 8781587017975575740452) (lf 11074084997)) (node (lf 12684992653) (lf 1135002771930857488) (lf 12684992653) (lf 12684992653)) (node (lf 1044949476249747592) (lf 1144024264971190336) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 1071986464089030764) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 3342701) (lf 9003056050843736145988) (lf 5167751181)) (node (lf 134702591025301) (lf 7527091324072197799966) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 139654083887216) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527921232) (lf 9076734907762302648328) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10256632915856606773254) (lf 1335336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 13690830888) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 7231862345302922264590) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413499013) (lf 1080976073842098252) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 117659421818926) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 6125057705276382412822) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 8560172046994641551398) (lf 4764852231)) (node (lf 11745452199) (lf 116553870213136) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 112163608428616) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 7674476113383164837896) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81604190059559036492267526) (lf 3416479) (lf 9076843033735778336848) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 9298077834343338311710) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 1130484879457419272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175145169) (lf 7305586270103599759372) (lf 16175145169) (lf 16175145169))) (node (node (lf 118209782145159) (lf 1144008874291871788) (lf 118209782145159) (lf 118209782145159)) (node (lf 499765) (lf 1135023662652096552) (lf 499765) (lf 499765)) (node (lf 16980386013) (lf 828747553519894548) (lf 16980386013) (lf 16980386013)) (node (lf 958521) (lf 9002839848374808018958) (lf 958521) (lf 958521))) (node (node (lf 88859811120685952352403462) (lf 17046986878) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 900818886352961588) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 936849887965347896) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 9002758787979561713686) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 9076861016248450646038) (lf 548871)) (node (lf 10920940896786378440712) (lf 1144052856904466556) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120453641) (lf 139650057355316) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1098986071620747332) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926016521) (lf 3244369) (lf 9002893914660080746552) (lf 40134926016521)) (node (lf 7717969971) (lf 1144052852273938448) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 7231862342004387381256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422740499) (lf 1335312) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 1008901980485435432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 1130534357481406472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566517) (lf 7305793435686459179020) (lf 8389566517) (lf 8389566517))) (node (node (lf 156136825651220) (lf 1135007172595253302) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292335) (lf 9371864818334892130348) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 1062934734277804054) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 6789140490831622602772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3260711) (lf 9002839860469435924516) (lf 1089541)) (node (lf 59926403915789) (lf 112155286634512) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 8265060179407863906358) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1130533262801600592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3162467) (lf 9076861034940148318264) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 95668115193886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 9076626821371245559816) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136283283) (lf 10603749406) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 116553870213160) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 1062934733606715404) (lf 1007711) (lf 1007711)) (node (lf 2023543) (lf 6789068429939049660430) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 13423370312) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130533259848810532) (lf 1990885) (lf 1990885)) (node (lf 139654890127584) (lf 8781478922788425629716) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 8781695104366632828964) (lf 13221601413)) (node (lf 130304812884133) (lf 954862082686615568) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1144026463994478656) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1108015261108060268) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567463469188) (lf 3285391) (lf 8707800060372300988486) (lf 94567463469188)) (node (lf 9002857885867424759972) (lf 9371765731446508404766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 9298167936022699835476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194345) (lf 9076842994153359736840) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159251) (lf 123158389325864) (lf 12282159251) (lf 12282159251)) (node (lf 1466523) (lf 1080976068271767592) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130531059349127182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280365750) (lf 8781388847497343172622) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1026919682631049378) (lf 14362632278) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 139649654702126) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1062940781927301158) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9002902911963730853926) (lf 9597689991)) (node (lf 16040452263) (lf 13422362640) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114897932) (lf 8855355999663247949896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 9002641686692668473352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911367) (lf 3539325) (lf 9003074085033454960744) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 123155906297886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 1130493675550572552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 9076473701182937939980) (lf 1990771) (lf 1990771))) (node (node (lf 12416376981) (lf 98966985769012) (lf 12416376981) (lf 12416376981)) (node (lf 1024061) (lf 810742495222071340) (lf 1024061) (lf 1024061)) (node (lf 1135030266232471756) (lf 1044920335634071572) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1024123) (lf 9002893891570336563214) (lf 1024123) (lf 1024123))) (node (node (lf 1035927981531652258) (lf 963886881576763476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 1135006070465888308) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1062950677531951160) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 8560117995003019984918) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7231871364596804927524) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 819741997224149008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416069) (lf 900819985864589366) (lf 5436416069) (lf 5436416069)) (node (lf 16577781959) (lf 936857584546742342) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205152082650513412) (lf 3342681) (lf 9076689898154307928120) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 918821190502776862) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 131955086458956) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 9002749773083725561864) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 116561319460880) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 12080021544) (lf 35737953558581) (lf 35737953558581)) (node (lf 712789) (lf 1130538755527983112) (lf 712789) (lf 712789)) (node (lf 139104664576213) (lf 8560181039900245147660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 34636696838159) (lf 1335360) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 138550008840236) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 747687708499165220) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902398014) (lf 8560027921910960783380) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 138546786926608) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 131953610063926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 1062977065811017832) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140957195) (lf 3178857) (lf 8560181070686570725444) (lf 1140957195)) (node (lf 101716973740197) (lf 9371729702649489375262) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069898653896) (lf 123159664394326) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788341934) (lf 8707745983091911983112) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283269) (lf 1135014319085289502) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 918844280247222312) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1107970729880502284) (lf 1810635) (lf 1810635)) (node (lf 8523800631) (lf 6789077437138304417806) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400995) (lf 13690830915) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1130537657895387172) (lf 1990887) (lf 1990887)) (node (lf 17047617760) (lf 8560172037099036901396) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231952430489609371686) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 900819985864507408) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 16107044928) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 1108016360619688046) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112161729912964) (lf 3482023) (lf 8781695123058330501190) (lf 112161729912964)) (node (lf 9002857885867424645268) (lf 1134993975837982750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 9298240000213807661152) (lf 5704818709) (lf 5704818709)) (node (lf 1974511) (lf 6051171644292049518604) (lf 1974511) (lf 1974511))) (node (node (lf 14429708439) (lf 138551552344104) (lf 14429708439) (lf 14429708439)) (node (lf 2056347) (lf 14362001448) (lf 2056347) (lf 2056347)) (node (lf 794717) (lf 1130534357884059662) (lf 794717) (lf 794717)) (node (lf 9372058511608756486326) (lf 7305658328797149446158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 9371954891426951331886) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 1098969578946330662) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 9002947947960004640806) (lf 10134610055)) (node (lf 96218744414351) (lf 954875276826345488) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 117661166649416) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 6789041405042750504968) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95668115988618) (lf 3441023) (lf 9076897092324469669996) (lf 95668115988618)) (node (lf 135802102669491) (lf 9298113863140357341214) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 1130504670667014152) (lf 7986667591) (lf 7986667591)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220745) (lf 954870335466537012) (lf 1220745) (lf 1220745)) (node (lf 138551150149804) (lf 7896026213243641315372) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510338079) (lf 1130537656821645332) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 8560226076996030562318) (lf 2056435) (lf 2056435))) (node (node (lf 31338833174565) (lf 1135023665269669972) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 7896107282434980642868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 1130537659237564472) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 8560172038198548529174) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8707610890496253411364) (lf 1204359)) (node (lf 11745452171) (lf 954849988058529808) (lf 11745452171) (lf 11745452171)) (node (lf 4899512329) (lf 1008906378532094006) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 3539291) (lf 9002947957855609290808) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 1008893184392364062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 8265096220299510841420) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573222) (lf 8560036922513145774088) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3556941843) (lf 131952334995472) (lf 3556941843) (lf 3556941843)) (node (lf 4362543159) (lf 900819985864507432) (lf 4362543159) (lf 4362543159)) (node (lf 794709) (lf 828747552983023628) (lf 794709) (lf 794709)) (node (lf 139104664461493) (lf 9076734909961325903884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 131952334995520) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 882795697320525860) (lf 876645) (lf 876645)) (node (lf 17114718431) (lf 7305658332095684329492) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 9002902910864219226148) (lf 2483200005)) (node (lf 130303739125925) (lf 11543085072) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 8855446061760190873654) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1099005862830047336) (lf 1925227) (lf 1925227))) (node (node (lf 3020038157) (lf 3342697) (lf 8560226106682844512324) (lf 3020038157)) (node (lf 134702322573461) (lf 7896017198347805163550) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 131956428636256) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946257) (lf 9076689871766028861448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47830836371475) (lf 4295295011) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 1008916274136809512) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130493675953225742) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 8559964868217642598414) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88253503491431971867082756) (lf 963882483530252364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 112161863598126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 1130504672680280102) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 8707908119275567382548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8707691956389057855526) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 1144014369366392848) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 1008922871206674496) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 6124949611188743929864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25839664226311) (lf 3187075) (lf 9076897071433748742214) (lf 25839664226311)) (node (lf 65424767508519) (lf 9298059819944828796958) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177961) (lf 6789068428839538032652) (lf 16175177961) (lf 16175177961))) (node (node (lf 100615985488019) (lf 954857689941966892) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 17046683688) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 738675560972320788) (lf 761933) (lf 761933)) (node (lf 7986815033) (lf 7231952417295469838350) (lf 7986815033) (lf 7986815033))) (node (node (lf 88858040197222780681601030) (lf 16107724912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 7822239241346715402292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 882806692436803640) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 9003056034351061729318) (lf 13355901063)) (node (lf 16174669997) (lf 14362001424) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323533) (lf 139651399532616) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 8707529810309797806088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898509) (lf 112161125400643) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 9372080983420424912926) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1130512367248523272) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 9002758782482003574796) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165137297544) (lf 1008913530995081268) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592287) (lf 1135001672419377196) (lf 4362592287) (lf 4362592287)) (node (lf 12913288357932668993566) (lf 747682760361295894) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 14020088513050675216444) (lf 9076842997451894620174) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57728185999399) (lf 1135024766928781398) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 112162266251316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 8781541974282720559126) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 8707908120375079010326) (lf 90117)) (node (lf 57728185999369) (lf 1135030262339436640) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1062957274601717828) (lf 16040927463) (lf 16040927463))) (node (node (lf 40133315338247) (lf 3457357) (lf 8560172056890246201400) (lf 40133315338247)) (node (lf 1966252) (lf 1135023662652096528) (lf 1966252) (lf 1966252)) (node (lf 8117504253868195217548) (lf 8855401035659521736776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 9076473698983914684424) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1204243) (lf 109962102112272) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 11543085096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1062934733338279944) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329415221) (lf 8707691942095406694412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6241296397) (lf 954863187500105782) (lf 6241296397) (lf 6241296397)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130512368188047382) (lf 17114587295) (lf 17114587295)) (node (lf 16980484317) (lf 7305586274501646270484) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1597579) (lf 3162407) (lf 7674674287159932289060) (lf 1597579)) (node (lf 24741897609229) (lf 100059182333968) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 9371846809433940754486) (lf 7047028745) (lf 7047028745)) (node (lf 62129453998121) (lf 1044949473161969744) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 3490145) (lf 9076843020541638803512) (lf 9597722763)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 8855446073854818779212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203907735727) (lf 8560117987306438590472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981059645083369476) (lf 819744752982736926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543145) (lf 109955995140136) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 1130517865075179532) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 9076861010750892507148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1335331) (lf 13422362659) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 7379517380278345973806) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114833121) (lf 7674674278363839266836) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 9002947946860493013028) (lf 13221568645)) (node (lf 15906349229) (lf 819754091852234768) (lf 15906349229) (lf 15906349229)) (node (lf 1044949476249731208) (lf 13690830912) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1130534364192292972) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 9076843027138708570180) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 100066161770526) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 139654889193596) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 8707908112678497615880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777031044682629126) (lf 1597480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 954875276826345512) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1130512367651176462) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 7305649321597894688782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229502117) (lf 14227767331) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 123156980039726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1130517866820010022) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 6789140491931134230550) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 9002893904764476096550) (lf 2617434119)) (node (lf 11745452175) (lf 138546787123216) (lf 11745452175) (lf 11745452175)) (node (lf 100344237589254090412032012) (lf 7822338331533634011208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630434348) (lf 8559919828922833928200) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9961376916589078724614) (lf 3441021) (lf 9076861048134287851600) (lf 9961376916589078724614)) (node (lf 93694038668630720082395158) (lf 9371864810638310735902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 698140414741495816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1974505) (lf 7674521151578461880332) (lf 1974505) (lf 1974505))) (node (node (lf 7896026205551422750854) (lf 11678277678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 1080987063388209192) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1130504671472320532) (lf 14832804045) (lf 14832804045)) (node (lf 860217) (lf 9076626824669780443150) (lf 860217) (lf 860217))) (node (node (lf 100617059360903) (lf 17046683715) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 12080119860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 1130517868027969592) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 9076545764274534137878) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 9076870023447705403414) (lf 77978150488493595035746308)) (node (lf 10920940896786378424328) (lf 86864103194640) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7047028807) (lf 8265096207105371308084) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1130537660042870852) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740061023700435124228) (lf 3293521) (lf 9076680890955053170744) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 810734797835272222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898083468) (lf 116561923440716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 7674584199774221926408) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 548880) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 819754091852234792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1098963530357309448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 7674728317161321299980) (lf 7852433461) (lf 7852433461))) (node (node (lf 156136825651212) (lf 1144014371850010678) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292319) (lf 116559775957036) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 1130534358420930582) (lf 15101321425) (lf 15101321425)) (node (lf 69826975227967) (lf 7231862348601457147924) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 872488965) (lf 3309863) (lf 9076626836764408348708) (lf 872488965)) (node (lf 11068316684945203691532) (lf 327696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 116560447045686) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 1130534362313244752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 3195235) (lf 9076870042139403075640) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 7895990176750040891422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 131955623329876) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 7305793433487435923464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147925125) (lf 13087522846) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 123151745286184) (lf 499755) (lf 499755)) (node (lf 12765696389844770111562) (lf 1130533258238197772) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523800691) (lf 9002677718788222386190) (lf 8523800691) (lf 8523800691))) (node (node (lf 417827) (lf 954873077803057187) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 11677466670) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163)) (node (lf 17047716080) (lf 9002839851673342902292) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 9003056033251550101540) (lf 11074183301)) (node (lf 130303739076749) (lf 1135006070465789968) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 14227767360) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 1108015258960576620) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159649513604) (lf 3309935) (lf 8781587036667273412678) (lf 112159649513604)) (node (lf 9002857885867424759956) (lf 918821190502973470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 9003074032256896827400) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 131952334995496) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 1135019264605519912) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1062934733740933134) (lf 1810525) (lf 1810525)) (node (lf 1144050111280234678) (lf 9002749776382260445198) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1026915284114751620) (lf 14362001475) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 8265096203806836424750) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1130533259983028262) (lf 7047258149) (lf 7047258149)) (node (lf 3416479) (lf 8560027923010472411158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 9076689888258703278118) (lf 10134560903)) (node (lf 12819226767) (lf 954873077803057168) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 9298077857433082495048) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 9076428662987640897544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 3359103) (lf 9076861061328427384936) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 131951999451166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 747682759421771784) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986913395) (lf 6789140486433576091660) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237129) (lf 12080930868) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 7674737325460087685134) (lf 1040507) (lf 1040507))) (node (node (lf 1035923583015338118) (lf 1008922875703066708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 1144013269854847028) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1130533261190987832) (lf 15369543845) (lf 15369543845)) (node (lf 3211535) (lf 9002839852772854530070) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 7305658340891777351716) (lf 1335429)) (node (lf 11745468587) (lf 86865713807376) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 12214337590) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1130517868967493702) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205152083120300038) (lf 3359067) (lf 8560226100085774745656) (lf 9740205152083120300038)) (node (lf 12282388627) (lf 10603528222) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 138552156323916) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574767) (lf 6789149491433807593480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 117660831105040) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 954862082686615592) (lf 31339772813353) (lf 31339772813353)) (node (lf 794711) (lf 698136016963354636) (lf 794711) (lf 794711)) (node (lf 139104664576181) (lf 9076689873965052117004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52231030431767) (lf 548928) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 139649520484396) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 1130494776941264932) (lf 1843421) (lf 1843421)) (node (lf 14093884496544365527102) (lf 9002749779680795328532) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 139646432772112) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455598217) (lf 138550679928886) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1130533264412213352) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5167489035) (lf 3211625) (lf 8707755023276515573828) (lf 5167489035)) (node (lf 134702591025331) (lf 7527082316872943042590) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 131955757547606) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144045712696983726) (lf 9076680864566774104072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087049461892) (lf 1144003926154002462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751533025017898) (lf 13422362664) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056413) (lf 1130538755796418572) (lf 2056413) (lf 2056413)) (node (lf 7986667575) (lf 7231799294908138962958) (lf 7986667575) (lf 7986667575))) (node (node (lf 1466531) (lf 13691805772) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 8855337970971087274030) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547)) (node (lf 16913400032) (lf 8560181044298291658772) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 1105927) (lf 3359035) (lf 7305739406784581795878) (lf 1105927)) (node (lf 61026049810471) (lf 12214255632) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921869) (lf 16912449600) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722712141) (lf 1130538762373087342) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171471) (lf 3252619) (lf 9003056051943247773766) (lf 1171471)) (node (lf 1499191) (lf 1144001175226941470) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 9372081019704308629600) (lf 7852433429) (lf 7852433429)) (node (lf 16175194321) (lf 6789041407241773760524) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159239) (lf 139646432993320) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 15033172008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 1098963530759962638) (lf 8389369941) (lf 8389369941)) (node (lf 7986913385) (lf 7674593210272011567118) (lf 7986913385) (lf 7986913385))) (node (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182341) (lf 819754092523339828) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 6789149499130388987926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 9076734924254977064998) (lf 11208351879)) (node (lf 131403384971431) (lf 1008918473160097808) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 123158724870216) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 7674485120582419595272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95668115988614) (lf 3506559) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015777091751) (lf 8855401012569777553438) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839052823) (lf 882790748243132424) (lf 5839052823) (lf 5839052823)) (node (lf 16443662547) (lf 9002749775282748817420) (lf 16443662547) (lf 16443662547))) (node (node (lf 1515669) (lf 963869287243235380) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 918828887084367916) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1107970730417373204) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 9076734911060837531662) (lf 2056427) (lf 2056427))) (node (node (lf 22542605918217) (lf 1144030864524427348) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 8855337974269622157364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 1107986671658254392) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 9076680872263355498518) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 9002758795676143108132) (lf 1335431)) (node (lf 15772016811) (lf 1134993975837704208) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 1135007169977516086) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 1130533262130511942) (lf 7047258185) (lf 7047258185))) (node (node (lf 109960357789828) (lf 3162463) (lf 9076734934150581715000) (lf 109960357789828)) (node (lf 1482805) (lf 1134993975837786142) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 8855392030659290234956) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567834670) (lf 8707610875103090622472) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704425491) (lf 138549404860432) (lf 5704425491) (lf 5704425491)) (node (lf 3825655849) (lf 918834384642424872) (lf 3825655849) (lf 3825655849)) (node (lf 696393) (lf 1130504670935449612) (lf 696393) (lf 696393)) (node (lf 139104664330421) (lf 8707908114877520871436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 138549404860480) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 8855446056262632734764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 891802896575283236) (lf 827459) (lf 827459)) (node (lf 17114718399) (lf 8560036929110215540756) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 9076689887159191650340) (lf 4630683653)) (node (lf 12684992677) (lf 954857684640038928) (lf 12684992677) (lf 12684992677)) (node (lf 936859236700815496) (lf 9371954895824997842998) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167521805) (lf 3178861) (lf 8707800059272789360708) (lf 5167521805)) (node (lf 103916265447589) (lf 9297969747952281223198) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 138553498501216) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 8560226073697495678984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832446984211) (lf 10939269160) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548443) (lf 1080973869248479272) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 828747553117241358) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 9076473702282449567758) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274378863047984037892) (lf 1008918477656555596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 7896125293534955274286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 9003056024455457079316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 9002839861568947552294) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 109955995140112) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51132727140365) (lf 1135023662652096576) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722466349) (lf 6789032397843495747592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603766799) (lf 3219847) (lf 8707908152260916215888) (lf 25840603766799)) (node (lf 65424767508503) (lf 112160789856286) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 698136016694919176) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175177937) (lf 8559955859918876213260) (lf 16175177937) (lf 16175177937))) (node (node (lf 118208171532435) (lf 963864884028997667) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 963886874261880872) (lf 532541) (lf 532541)) (node (lf 1024093) (lf 1130493676355878932) (lf 1024093) (lf 1024093)) (node (lf 974905) (lf 7305739393590442262542) (lf 974905) (lf 974905))) (node (node (lf 88859811120685952419553314) (lf 16912769148) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 8264961099116549947444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130511270958104632) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 8560036930209727168534) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 9076843010646034153510) (lf 13356032135)) (node (lf 1425580) (lf 15033171984) (lf 1425580) (lf 1425580)) (node (lf 130306960629957) (lf 7896161336625625464904) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 6124994647185017716744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 10939072528) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669463) (lf 810742494416699432) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 936833943771676680) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 9076545758776975998988) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 1144008871808335916) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1130494776001740822) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050138345532) (lf 9076861011850404134926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241161) (lf 1144031961552699427) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 936856485035114564) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 9002902903167637831702) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 9003056025554968707094) (lf 155653)) (node (lf 10920724715757726105608) (lf 1135039058432458864) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436416071) (lf 131953475846196) (lf 5436416071) (lf 5436416071)) (node (lf 16577798375) (lf 1130533261996294212) (lf 16577798375) (lf 16577798375))) (node (node (lf 22541129293829) (lf 3539277) (lf 8707746009480191049784) (lf 22541129293829)) (node (lf 1466419) (lf 1144030862041055248) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 8855446071655795523656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 6125057697579801018376) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 112155286593552) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 95661806960680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 9002839847275296391180) (lf 8389566565) (lf 8389566565))) (node (node (lf 156134677839884) (lf 963870386754863158) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341871) (lf 7896125292435443646508) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446814) (lf 1044920335768289302) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980484285) (lf 8559964871516177481748) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8560118002699601379364) (lf 1597587)) (node (lf 59926403964965) (lf 4295294992) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 112162400469046) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 1130531063778312272) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624254603) (lf 3514795) (lf 8781713129760258621496) (lf 13624254603)) (node (lf 64325255864341) (lf 9297933719155262193694) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716465226405969936) (lf 9371954907919625748556) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203773485231) (lf 8707691939896383438856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925139) (lf 918841536971112478) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 112155286831144) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 1044920335097200652) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 9076897039547911536652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 13423108168) (lf 303139) (lf 303139)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 17114734817) (lf 8560117993903508357140) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 9076734923155465437220) (lf 10000375941)) (node (lf 15906218125) (lf 98960341893136) (lf 15906218125) (lf 15906218125)) (node (lf 1663051) (lf 954875276826345536) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1099008061853302892) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3211631) (lf 9076861041537218084932) (lf 112711552835723)) (node (lf 134702322458773) (lf 7896026205547059920926) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 9298122900026426048596) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 8781695088973470040072) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777044238822162438) (lf 116561319460904) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 963882476215304232) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 936833944174329870) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 7674584203072756809742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229436549) (lf 14227767363) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 131953073193006) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1044926383417786406) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 7231862349700968775702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 7674737338654227218470) (lf 4764917767)) (node (lf 12819226791) (lf 139646432968720) (lf 12819226791) (lf 12819226791)) (node (lf 100344827885064449117683724) (lf 7896125307828606435400) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623227781164) (lf 8707493781512778776584) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9076897076931306881104) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 116558836432926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 1130485978969063432) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175145169) (lf 8559964867118130970636) (lf 16175145169) (lf 16175145169))) (node (node (lf 1237141) (lf 1144009973803499566) (lf 1237141) (lf 1237141)) (node (lf 499757) (lf 1144037459110920232) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 891797948303196180) (lf 16980353237) (lf 16980353237)) (node (lf 1693418338862825528) (lf 7305793436785970806798) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 127005875364007) (lf 963886874261880867) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 954862082686713908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1044936279022436408) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 7231952421693516349462) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 9076897045045469675542) (lf 1106053)) (node (lf 1400875) (lf 774706000279355408) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 9298167918430513791028) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 1107993270875504708) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205138888510980100) (lf 3211609) (lf 8560181064089500958776) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 819741997224230942) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 117661435084876) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1597456) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 98960341893160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1130537656016338952) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329300533) (lf 8560172032700990390284) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1279072875734794252) (lf 109962102112320) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 1130537656955863062) (lf 15101321425) (lf 15101321425)) (node (lf 69826438225983) (lf 7305649324896429572116) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 116553870016528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 117659958689846) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 1130537660848177232) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 9076897063737167347768) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 138552693194836) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 7674728314962298044424) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408773) (lf 954852741804097566) (lf 14295408773) (lf 14295408773)) (node (lf 516147) (lf 138546787123240) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130534357749841932) (lf 1827037) (lf 1827037)) (node (lf 7986896951) (lf 6051207674188580175886) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 13690830883) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1008901980485582894) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131)) (node (lf 17047716064) (lf 7305793440084505690132) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 9076843009546522525732) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1144013269854748688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 14362001472) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 1130538762238869612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3342703) (lf 9002947965552190685254) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 10603724830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 9298239993616737894484) (lf 5704933445) (lf 5704933445)) (node (lf 16175194345) (lf 9076861008551869251592) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546503) (lf 131954482479144) (lf 10671546503) (lf 10671546503)) (node (lf 1400987) (lf 1144026463994478632) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1130533258372415502) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 9076536752677232869390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026919682161262724) (lf 14362894422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 8855401021365870575662) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1071947981182058534) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 8781388851895389683734) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8560226090190170095654) (lf 11208302727)) (node (lf 16040583343) (lf 1135017065582231568) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871749) (lf 9371864833728054919240) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 6051171642093026263048) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86871016292486) (lf 3383707) (lf 9076897090125446414440) (lf 86871016292486)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 7986896947) (lf 7305649320498383061004) (lf 7986896947) (lf 7986896947))) (node (node (lf 1515671) (lf 12080144436) (lf 1515671) (lf 1515671)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 8560181040999756775438) (lf 2072827) (lf 2072827))) (node (node (lf 1035927981061849222) (lf 1008922877850550356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520135) (lf 109963242962996) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041038983332) (lf 1071957876786708536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244303) (lf 9076626829067826954262) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 7674593222366639472676) (lf 1597573)) (node (lf 11611234443) (lf 918821190502694928) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 954863182198341686) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1044943975603830854) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152083120300036) (lf 3391835) (lf 8707800052675719594040) (lf 9740205152083120300036)) (node (lf 16308953267) (lf 954849988058611742) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 139651667968076) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 7231871349203642138632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 123156241842192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1008905279020367912) (lf 3825655861) (lf 3825655861)) (node (lf 712777) (lf 1130484879725854732) (lf 712777) (lf 712777)) (node (lf 134706483601589) (lf 8560226075896518934540) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288081174635470870) (lf 1597504) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1144019320927797406) (lf 8265096202707324796972) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843409) (lf 828752501791981604) (lf 1843409) (lf 1843409)) (node (lf 17114783983) (lf 9076536755975767752724) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 8560181053094384680996) (lf 2483134469)) (node (lf 11611234469) (lf 94562295316496) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 8265096208204882935862) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 1071984265065775208) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 42334217674763) (lf 3228009) (lf 9002902928456405270596) (lf 42334217674763)) (node (lf 99517816152213) (lf 98966650126366) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 138552827412566) (lf 131955422757064) (lf 131955422757064)) (node (lf 1974385) (lf 7674737322161552801800) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 94568939094056) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 954873077803057192) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 698139315632504846) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 7305586271203111387150) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351717) (lf 954875276826345507) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9298059828740921819182) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 8560226080294565445652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 7674674288259443916838) (lf 1006706695)) (node (lf 34637770711055) (lf 954863182198259728) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 17046683712) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 1130538762775740532) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17043571204107) (lf 3424633) (lf 9076843028238220197958) (lf 17043571204107)) (node (lf 31339772796967) (lf 7527172388865490616350) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 129752774959212) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 8559928838321111941132) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429642887) (lf 94568939257900) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 16107044904) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 698140415546802196) (lf 761941) (lf 761941)) (node (lf 974965) (lf 8560036925811680657422) (lf 974965) (lf 974965))) (node (node (lf 30239724199943) (lf 16107462768) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 7379517383576880857140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1107976778201088038) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 7231871356900223533078) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 8707908129171172032550) (lf 13355835527)) (node (lf 131403384938639) (lf 1144026463994478608) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 131954818023496) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 8559928836122088685576) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206178758790) (lf 3539327) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 9371909846634584522782) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667543) (lf 1130511267736879112) (lf 7986667543) (lf 7986667543)) (node (lf 16443662515) (lf 9076536751577721241612) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416360585) (lf 963877534721294388) (lf 12416360585) (lf 12416360585)) (node (lf 4362592311) (lf 11543248940) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 8707908115977032499214) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 1008923975214694486) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 9298059832039456702516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 7674737329858134196246) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 9076545771971115532324) (lf 1597575)) (node (lf 15771984011) (lf 1144001175226662928) (lf 15771984011) (lf 15771984011)) (node (lf 7047094345) (lf 1144014369366474806) (lf 7047094345) (lf 7047094345)) (node (lf 7047258153) (lf 1130534361642156102) (lf 7047258153) (lf 7047258153))) (node (node (lf 1138699) (lf 3318163) (lf 8707908139066776682552) (lf 1138699)) (node (lf 29140480991253) (lf 1144001175226744862) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843385361) (lf 9298113888429124780108) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 9002758780282980319240) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3556941829) (lf 139648916504592) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 12214255656) (lf 35737953542185) (lf 35737953542185)) (node (lf 794697) (lf 1130511268005314572) (lf 794697) (lf 794697)) (node (lf 1135041812513980628) (lf 9003056020057410568204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140077751713934) (lf 139648916504640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 9298167914032467279916) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 1130512369127571492) (lf 827427) (lf 827427)) (node (lf 140204310257855) (lf 9002758786880050085908) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 8560226089090658467876) (lf 4630814725)) (node (lf 11611185293) (lf 1144008871808172048) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 13422362688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 1108013062084804712) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217707533) (lf 3244397) (lf 9002947964452679057476) (lf 42334217707533)) (node (lf 101716973625493) (lf 9371756724247253647390) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 139653010145376) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 8707800026287440527368) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836371463) (lf 112155286634531) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 1135017065582231592) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130504671069667342) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8265060175009817395246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 9076843000750429503508) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 9076626837863919976486) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 112155286831120) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 1144031961552699456) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 7231754255613330292744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 3375485) (lf 8781695128555888640080) (lf 25840603750411)) (node (lf 65424633258007) (lf 7896125284738862252062) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 1130481580922486792) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974509) (lf 9076464693983683182604) (lf 1974509) (lf 1974509))) (node (node (lf 118209782145171) (lf 1080958479508570156) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 1008922871206674472) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045)) (node (lf 958569) (lf 7674674275065304383502) (lf 958569) (lf 958569))) (node (node (lf 88859811084653856798556166) (lf 16912449603) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 9297978767246163886132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 891813891691561016) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 8707610882799672016918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 9076861025044543668262) (lf 7305658333200028598407)) (node (lf 16107552940) (lf 16107044880) (lf 16107552940) (lf 16107552940)) (node (lf 121509793800333) (lf 8855392028460266979400) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 7231799291609604079624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361882121) (lf 100066497314832) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 819749693805658152) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 1130517864806744072) (lf 135804116164759) (lf 135804116164759)) (node (lf 9224480056519836713138) (lf 7231952416195958210572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1144013272338382900) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 109962706092076) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 828747553654112278) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 9076897040647423164430) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833158153) (lf 1144031966183538774) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 8265060178308352278580) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1130517868833275972) (lf 7986798663) (lf 7986798663)) (node (lf 3293461) (lf 9076689879462610255894) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 9076843001849941131286) (lf 155655)) (node (lf 10920940896786378440740) (lf 1144052854756982908) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 138550545711156) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1130534361507938372) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134925950981) (lf 3178833) (lf 8781532985775163473976) (lf 40134925950981)) (node (lf 3691421747) (lf 1080981565829988368) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 9298239987019668127816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 6789140484234552836104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5570207763) (lf 112161125400592) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 11677319208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1071941932593037320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566549) (lf 9076626823570268815372) (lf 8389566549) (lf 8389566549))) (node (node (lf 156136825323532) (lf 963877534855512118) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 6125057704176870785044) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 8781478931584518651940) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 109955994943504) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 7896125297933001785398) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1062963871671484496) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3539297) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 64324987297813) (lf 9371720695450234617886) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078722576) (lf 117661971955796) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203773452463) (lf 9002839845076273135624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 10940039198) (lf 14295408787) (lf 14295408787)) (node (lf 12416630964) (lf 524328) (lf 12416630964) (lf 12416630964)) (node (lf 778315) (lf 1130531059214909452) (lf 778315) (lf 778315)) (node (lf 1135041811574325428) (lf 6051198666989325418510) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 319523) (lf 13422362691) (lf 319523) (lf 319523)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349)) (node (lf 16980517089) (lf 8707691946493453205524) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 103915460010125) (lf 12080021520) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328511995280900106) (lf 1008918473160097856) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3244399) (lf 8560226107782356140102) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 9297978755151535980574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 8855446078252865290324) (lf 16309182611) (lf 16309182611)) (node (lf 16175194349) (lf 9003056017858387312648) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 117660831105064) (lf 10671546515) (lf 10671546515)) (node (lf 1466539) (lf 1008918473160097832) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1044920335231418382) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365782) (lf 8560027918612425900046) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 810742502000967812) (lf 14228676692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 138550143057966) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 1130531060959739942) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 7305649325995941199894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 8560181054193896308774) (lf 4765048839)) (node (lf 11745419407) (lf 918844280247222288) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 8265060189303468556360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 8781280757807751200776) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911371) (lf 3506557) (lf 8781713156148537688168) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 738675560167014408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1974481) (lf 9002686724887965515788) (lf 1974481) (lf 1974481))) (node (node (lf 10134659209) (lf 819754099167117364) (lf 10134659209) (lf 10134659209)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1130517865612050452) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 8560172033800502018062) (lf 2056315) (lf 2056315))) (node (node (lf 819750800901554310) (lf 963886879429279828) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 1008905279020466228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 1130531062167699512) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 7305739397988488773654) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 6789149506826970382372) (lf 1138821)) (node (lf 3154485291) (lf 810734797835190288) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9371954894725486215220) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 9002902921859335503928) (lf 79791760605864921497911300)) (node (lf 12148170899) (lf 86865713889310) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 123158993305676) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 8707601867903835865096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 116559171977232) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 900818886352863272) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1107970729612066824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329169461) (lf 7674737324360576057356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 112161125400640) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 123156845821996) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 1107970730551590934) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 7674584206371291693076) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 117653515862032) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 123157516910646) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582820) (lf 1130538760359821392) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1155085) (lf 3309923) (lf 7674737355146901635140) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 9297942726354516951070) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353737) (lf 139652204838996) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374702) (lf 8560172030501967134728) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295670933) (lf 963857187447529502) (lf 14295670933) (lf 14295670933)) (node (lf 516139) (lf 139646432968744) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 8523800663) (lf 6124994650483552600078) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368227) (lf 13691543628) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1144009971319963694) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1098968479434702884) (lf 1925351) (lf 1925351)) (node (lf 139654890127584) (lf 7674728321559367811092) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 9076861023945032040484) (lf 13221798021)) (node (lf 1433647) (lf 100059853537296) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 15033172032) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1099009161364930670) (lf 1941613) (lf 1941613))) (node (node (lf 112161729912970) (lf 3457393) (lf 9076734941847163109446) (lf 112161729912970)) (node (lf 9002857884217955877012) (lf 954849988058808350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433477) (lf 9371954913417183887446) (lf 7852433477) (lf 7852433477)) (node (lf 16175194321) (lf 9076897037348888281096) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282224791) (lf 138549404860456) (lf 12282224791) (lf 12282224791)) (node (lf 2056363) (lf 14227767336) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1071941932995690510) (lf 8389402717) (lf 8389402717)) (node (lf 1144050110474928310) (lf 6789149494732342476814) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 9371909855430677545006) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 9002749780780306956310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 8707800042780114944038) (lf 13355786375)) (node (lf 16040452239) (lf 13690830864) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 6124958618387998687240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95667109314694) (lf 3408255) (lf 9076870070726705397868) (lf 95667109314694)) (node (lf 101717107957911) (lf 139648580960286) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054807) (lf 828747552714588168) (lf 6376054807) (lf 6376054807)) (node (lf 7718199347) (lf 7674584201973245181964) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416376969) (lf 954862087988478004) (lf 12416376969) (lf 12416376969)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 9076689875064563744782) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707295297670) (lf 1080980471888609364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 7822320306140008218676) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 7305793441184017317910) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560036937906308562980) (lf 1138823)) (node (lf 15772000427) (lf 10603446288) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 963870381587300406) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 1130531063107223622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004103) (lf 3490139) (lf 8781587028970692018232) (lf 13490004103)) (node (lf 16308920467) (lf 963857187447570462) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 7896161338824648720460) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438291503) (lf 7674593206973476683784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 123158389325840) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 1135006070465789992) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510256201) (lf 738675560435449868) (lf 6510256201) (lf 6510256201)) (node (lf 139104664461525) (lf 9002947933666353479692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081174635470862) (lf 116559171977280) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1441187619047702584) (lf 9298113870836938735660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1130504672546062372) (lf 843877) (lf 843877)) (node (lf 17114783935) (lf 6789149498030877360148) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 8781541981979301953572) (lf 4630618117)) (node (lf 11611234445) (lf 900814488306286608) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035209) (lf 8265105215404137693238) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033566408) (lf 1130534363923857512) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1140957189) (lf 3309929) (lf 9076689904751377694788) (lf 1140957189)) (node (lf 134702322573477) (lf 7822230222052832739358) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430988) (lf 139652339056726) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650327059) (lf 98966985670696) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 963880277192015912) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 738675560569667598) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 7674521152677973508110) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 954875284275494988) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 9371846805035894243374) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 828753601303609382) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 9002947938064399990804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 8560118003799113007142) (lf 1543577607)) (node (lf 61026049777679) (lf 1135007169977434128) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 963886874261880896) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 6051162634893771505672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 17043571204103) (lf 3449251) (lf 9076861042636729712710) (lf 17043571204103)) (node (lf 31339772698647) (lf 109961766567966) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 698134917183275016) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 9076437672385918910476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905047) (lf 11544059948) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 16912449576) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1130485979774369812) (lf 8389369933) (lf 8389369933)) (node (lf 974953) (lf 9076545759876487626766) (lf 974953) (lf 974953))) (node (node (lf 56628003266567) (lf 16107044931) (lf 56628003266567) (lf 56628003266567)) (node (lf 7822338331541218279556) (lf 100067638165556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 8781695105466144456742) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 14227767312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960662733) (lf 138551887888456) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091565) (lf 9076437670186895654920) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 98966985793588) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 9372026940224896368670) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 7674593209172499939340) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515657) (lf 1008905283517022260) (lf 1515657) (lf 1515657)) (node (lf 4362592303) (lf 1008900880973955116) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 738675561106538518) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 9003056021156922195982) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338833174537) (lf 1135024764781297750) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 9371846808334429126708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 891820488761327684) (lf 7986864231) (lf 7986864231)) (node (lf 3178773) (lf 8560181045397803286550) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 7231952429390097743908) (lf 1204363)) (node (lf 8633859947400709554314) (lf 95660598951952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 109963377180726) (lf 5436416009) (lf 5436416009)) (node (lf 7584161865) (lf 1130537660177088582) (lf 7584161865) (lf 7584161865))) (node (node (lf 1006739467) (lf 3375457) (lf 8781695115361749106744) (lf 1006739467)) (node (lf 64324987412501) (lf 7527046288075924013086) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192721) (lf 9371900864724097204300) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541540398) (lf 7231952413996934955016) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5704425477) (lf 774708756708950046) (lf 5704425477) (lf 5704425477)) (node (lf 4362543157) (lf 954863182198259752) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054145634376) (lf 1130512367516958732) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1135041812513980596) (lf 9076842996352382992396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1843359) (lf 918844280247222307) (lf 1843359) (lf 1843359)) (node (lf 175926223028280) (lf 7896017207143898185774) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 936838892849070116) (lf 843843) (lf 843843)) (node (lf 9408965512754617893054) (lf 7231952420594004721684) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 8707800041680603316260) (lf 9463472261)) (node (lf 15906218149) (lf 11677319184) (lf 15906218149) (lf 15906218149)) (node (lf 1044945627757707400) (lf 954873077803057216) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960491) (lf 1130538761970434152) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167489029) (lf 3309933) (lf 8707908145663846449220) (lf 5167489029)) (node (lf 134702591025317) (lf 819741997895434270) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 138554572243056) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138960) (lf 8781587002582412951560) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47832447049751) (lf 112163272884264) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 1144024264971190312) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 6789140487533087719438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274414894044026257412) (lf 1008918479804039244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 116559910174766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 891803996086911014) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 9076861015148939018260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 7305793449980110340134) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 524304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 1144037459110920256) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630988) (lf 7305541231908302716936) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 25840603750407) (lf 3391869) (lf 9003056057440805912656) (lf 25840603750407)) (node (lf 65425170161703) (lf 8265060166213724373022) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 698139315229851656) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177937) (lf 6051207673089068548108) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782210711) (lf 1135001675037114412) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 1080980466318344232) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 7852597305) (lf 8560117990604973473806) (lf 7852597305) (lf 7852597305))) (node (node (lf 88859811120682653817520134) (lf 16913031292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9371765743541136310324) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 8781397859094644441110) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3342663) (lf 7305793459875714990136) (lf 1122313)) (node (lf 16107552940) (lf 16912449552) (lf 16107552940) (lf 16107552940)) (node (lf 130305886822541) (lf 9298113886230101524552) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 8559964864919107715080) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250851340) (lf 10939269136) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802505322663) (lf 94562295316520) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1044920334828765192) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 7674674273965792755724) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 9298059827641410191404) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 882790749182656534) (lf 17114587351) (lf 17114587351)) (node (lf 16980549869) (lf 6051207677487115059220) (lf 16980549869) (lf 16980549869))) (node (node (lf 57728185999397) (lf 1080987066810892384) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 116560312827956) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 1044942876092203076) (lf 7986798631) (lf 7986798631)) (node (lf 3162391) (lf 8560226081394077073430) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p33810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c3b1876120e641b4838861123331b8c8cbc5db0c5d3d5e2b184869e9f05b47bc805900aa014c8c88f4f0eb61d8c7ab8f550a0a0eb4215860707ed46561468304a32306648c6c5950341462e1ae839ca0bf417c84987572135417e3b1875b21c13de6029918d0c2a0eb40ab83f89e6706bc0f64b2589a21eec43583bc8f3f1e7c7bc87631ec51e7e3ad87571ebd079e3b7879e800f0b4c07e805700b2016c02a8053000e079c5928f3508e23f5a592c2d300ae016402a8053164a3f6479b9166964b0b4c02b805900a62c947ea8425230618447f1805900ae014c8b187571fb52c9602b805500a618548b3918b1e65079e16980fd00b2016c02a8053164a079c7b5906508e3099c3ea41e780b2016c59281e7000e11c482f4503875606b4027802688e3016402d80551ea20664169805301da05b400f905302c611c4281875b20d511c6169805300b2016c02a8f51033203b400f816302da414c007917f1b8236fc238918f8ec6419a238c3ab0862177423883db230b12f42a441e785a6014c0d781e7164a099c0d782d31ea7016c02a805302da3d6c8c781ec89671d6c7b744718b2211c42594b25a322001c07e805900aa05b48c28f5320aa06641698053164a03b28c2c16d00b201548ca8f4f00b201540299163230946560b683ad05a6014c0cc80ed22fe458c8a5800f003e058c28084fb232a10948c185a507b211c42a48db90ec6371a8cad0510ec641828c8c2d3231b014c8c04d5191b61fe2461c8d91185353e6a88d4f0a91462e2129182a2eb17ac02783d89f03227443843f38dca0a02003c3f305a603f402b805900b6014c0038f811fea459c7ec4f8181fa016402d805302da3e043ea90649f0303f402c805500a6459c7a99055033203ac592c01f02c614148c5400787e60b4c02b805900b6014c8c680071fae1f560d781e6800f0b4c1f9918d00ae0164029916722c63f6c00381730f831d8c7e942e38da60a02003c05305a6459c02b805922c63f6c2e491750102020c03f8009000e00040bc8f81061e13441de886f0f821fec0918287017606041718757109e3f8c3ea861110b60a048c1839709562c928c6c16d231a45f48c8519391b6206a8c8c05900b601540298f511eb606bc0f7918f8c121d8c7b6518d80a6459c02c805500a6458c8be91851e9d45f60cc80f0a2c710ac410c60723051f263e48820815b05fc056426584ca09841a94fdfa2c60ef21f9c2d31fbe03f402b805900b6015479b816d22fa0fcc7b5826720c90fce02983ad07e6460c28286150c0e41cc3ab906ca2fb0ecc07e805900fe014c221843b0c0e0eb41fc850522fa41548c5c75b20e53f7e7ef91898b2a1b9c25b488f9192223a8bfc0a901d93f7e1d982d301fa015c02c805b00aa01fc029917f1fba3cdc0cc81511fbe3dac8c3c3ad07e53cde79b82671fb13f7e0cc917d1ea53f760cf808101063f7425c827901722c027eec19f08a20ecc040808300ae016402d805500fe014c00480010956461c8be8f2f1fae09bc2158fdf1fb617242f883bb0eba21ac7f087bb0f6622cc3bf86270d6e3f728c3c3b300b2016c02a807f00a606640b6917d1ea23d3c21591858ec63d528c1c3ad07e945fe16980fd015e06842af83b30102020c02c805b00aa014c8bf8483089603b47b58f53230306bc8ad517f89522cca8bec1af22f945e61d69178a2fb07b43048615087d45ee00f81629e67099c79951798c2a0fd28bbc61303d945d60408375164d45ce093812d004d45c62db871ea2df158c271516d8c2245ae1d683f8a2d30eb430a83f8a2cf06bc30a81eea2cb157c25484828fcb234c3f25163824645864378cd191921fea45ec8d311792e76378871c97372e6c668867917392e6e33a86811735457e2af8482a2bb236c435515b8c2a07b28acc8bd11a621b28abc831114120e64708838a2ab237c450515390e2227440f51518ace12228a7c86b11b62232880c84b11ae202a404c5a3220221a23e5c7cb101206228a6c86b11b622ca8a5c17b02fe03b28a4c70906c61de28a3c6410d09238e42588d711c518de2d287488c6b18d42d28636a28b16c42db86a8a28716942d386a8919f203c47347cf8f9e233a892c3652249450647588dca2630d84898513f861a44f61a38276a27706c40d98352a273112c2a451378eda0dbc3408786a2371da488d513580d2026c00780eca26701c407651318ed2156c384877885cf0dd4173512f8f9e1fc407f512d90ba20c647088088fe744741cc47d190c603fc3e887f28f6f1edc418821096ff0d741ac8b7e90932384424512b875e0ec42a45129818e07041265127822e1bfc27251258ab619643bd5123851a4486109836b06a5447e2ad8188a23b237c42e4ba386ee0dd45d142e7850e0b9a88dc55b0ef144662f383daa22f206488ac8d910451ac687e839e8d5f1abc2d786b081e303c400b80f2a22723d4432c3990fa71f4c43248a98f6e22a42d1511187221eaa420c8ed1081443e25e84e491bf238446f510d80d203b2885c379073a44260cb910790b6204e4768812a20b065c881c8f3102f229440b48eb91da23aa880c8d9115143fe1ce90fd91d623b442d50fb86ee43e61ad839d0172218c0c5880f8fa2203a3f7c0b903160e8607f880911c21fba1cfc3a106520e7a87bc55106b6062287ac57106f20652879c4490901) (ReplayFast.packedGroup 6 0x490c0d383a509e60f9443e889d105622dc0ee862704ae1ad492046538ca601fc923820303f6408c80a807b0c32006c006801d1b4211043ab875d208a410c378861305f2179c8e881e924520f6413084490c99491e211903f00a6493403d8079202a3f242fa92471f1e00b4924524da49a40cc2f9805324a348bc048524f8fae0242926c02d1f1e491e0b9876320452c960b28fc88ca7194c3b19023205e3a2c20d8053248e01ec80a81fb1649492e0fd85f5249302443ef87dd10b2227445c882b0c4e1ad435b9241a4824102592c031074605cc0488f8f164a1f6211bc241046e0d4a923c763204605b481985f30ca61d8c811902f1d16106c01880531f9249161d181731f1e13cc26883e5077a489e8ae88768ca740bc329803b244d194e817806f206601b480a806b1f92419481f80530ca6490e0fc8177204547d644e882a8ca710048fa81a708020e8c31386b50d6e41049208825105a236c42c88ab10d621fc1dd83e5242e194c27690450b46182c3ca86e90e8d49060d381df244207741699045049e48fe305879523a216dc355523d848a0334228847f205e00c41dd523b801a005c2e2903f0b920914817847f019948e68c488b0a46f00b40b28f8ea46b1a14919c5b70e3948c61d185d3099e0ef2917c7df10b221fc8dd450f874a21ec1f0450d8a1a14dc287522d80f645e2915c4bd0a1548a637885e70b81489e0b88f8ea44b13441de5223a432051288cc3ab22314886170920aa43f1d8c3ae90230582410a90ec02f00563bba90dc3a507ca050c90cd1f910f5485e2fe84f707c9485645b8091242722743ee430b8c2201bc1fb430986120cfc1855211807e475a907c5db0c6541ce0d29072a41b1c74148868aa417069c9005209904e481e46987eca40b069c0fb81dd240746c404852018bea018c0ef51ff8de21d321f8c3ad07e147f60d3810505ae077c0a291fb905247e6464880285a301d41fa42cd85a20cdc166515ba20606525b6c07b22b52da60a885810a151c9e3938be906ce2da2393c35d06ae0d645b64721835a011c0e3468b8e4e16a439046878d16169c34351f78952157c245483b91a220ea62dc7090e16316a41fc867107d47d645888d910ea46f28f9c5eb039d47c626c8548a3df028c06451ed8de21c7a8f5c6f10bce1c7a8f3c389060547762df80269ebf47ac7af4f05a3ba479c8f64f01a3be3c043ae8f049ebf3d7c3ae8f60a3db477484951eb8ec61d847bb51e98bc611fc34551e78ec2437a84bd093212e1adc84a51e5893e126464751e390b222e28f0c5e3228d477e3b187611e3941962f985f520c906ee0d28035045206ea8eec7630eba42628edc6f123a1476605180eaa3af028c06651d58ede1db43d6474f8de21c8a3a5c74b0b621d3a0f7c61303dd474e07782150146093242bc33310ce215a428c8d710a1474630587950e91473e3a48747060214228e6c17f0195472e25f86fca393028c07651c78362085401351c5a34e024a8e1c7551a1546a602d91a8a3830b640ef51bf803617028dec60123770e941f150ad8eba1d8c85651b984de0a028dbc3a500ce0f928dac28d06a546ce0d7860f0b8146c688a87d6a35f46bc5258707149146be384870b1505206e047881b235b236c3ec51aba22a22c2445c89d1115221e8c48886a3530e941f1808f234f21d446c87d69ef300647bc51a58842101c67c51a39be20a846b851a18b821dc437b8548a33f180c317519d834a454c0df519186ee0e6246ac35b07351f363e688d4a3170e8c1dd518991b221d28c0c5350a8e120a8b3c1a503751dde3b487768de71dc437951518746172420983ba8de71bcc2a450738542172c01c81bc9fc305442c0819c819f033c00780d09fbb158c1e084829fb30ddc8c54fd58e2e1c442e04f3786ce19743bd45238b120e74234c8a3114a218a232c4650a4611a2798c4d303113cbe0d680410bd20afc0e6489f809a0f5a3ddc00b0f761ee23fec647089d0fe603c83f88f8b23ac44f43f9875a141430883f88f830e440f344b78bba0f52259c5cb0375029e0d780a681e7459c30a83ad01e6057c1fc40a785ee07b2003c4b300ae001c02d80591fae015479a826701fa3fd43738280800f12cc07e805700b2015402980071fb23cdc7a840838f8a1ff2003c0591e6212cc02b805300aa3cbc8b18fdb1faa03cc077819b014e1f047ee80070106307c02b805909663cc402a8f2f00a63f5407980ef0152458c7ed80af084a1d747f0819f0dce1ecc83984b69fab016479884b300ae014c02a8f2f22c63f6c13582630f823f547eecd7b1af21d5c3ae8fe31fc20bc42ca86e70f661e041a94fd589663cc402b805900a6458c7ed8fd5230618443ab8fe29fab015c02c84b31e620154797805322c63f6c05784251faa1d7437391891fc212a47ee87b322fe41ce3bf91508f83016402b805322c61f047ed4f518c2a3ce60d781ea9e6318540d7805303d612cc02b805500a6099c8c08f4f1e721d8c79882f90eae3cea7a7c6e5085618d2259c0fd00b2016c02a80531e9e12cc7b5907320c912ce7a7805900b6015425991911ea13d6e26b84db0a913d4e2c381a089673d3c02d8055233a3d4c17b830109663d6a7a9cf4f233a06bc7a9519d80a641ce0cc9072a33706bc30481eaa0e7099c0794f79803e03b27a7cf7901fa01640b68f4f20aa)) (q (ReplayFast.packedGroup 6 0x344819874f208a4aac80a929324e24abe2ff81a705c2480c0ef52ab81a240cc95592718c0e0eb493852aba55a4aac77752ad81ee48dc7a252ab81a240cc048929d205e0e8c8cd86070fb2236c43592310776410c22885db0c5e09e4067523784ce466a068d237255600a4018921d205e11fc12280d0a55316cc2da8026a46f016c3a79045207e4aa480a92ad1f9248dc955c74f00b64aac04852ad874a0b8490b926323eb47d443e52aba08a1f7c42c887f24bd4aa63a790450bfa016c1ef807f0c12466c920824f248e4104953c87d0c762274465869d0d6a4a6e31786350bba10ea949cfc9251706648e4474f8c0a4a843a7526f90d6236c3ec8090a4b711fc1ec474f8e9e405492d903324de0eb43028da11b3e00a4018921d205e177421383f707b213e427f927388fa11bc2a4526f80b249cc9379022a4e701649398090a50f17749495271806249c2940c4f90a9149be9408090a4b71d3c80a8059207e496c02c926f204605cc048802d1f1d49be02c8091000a143c91b8fc88a1f016416b84f3028a200c464850ea4b71f7492d889d05a64a2a935c02d24f1493612780ee8e9f18146d08d9f035e493481981eb03da4a7417e8301205e3f241d1803100ae02443ec88db10d61d3c91883bd2086132c2ed86f10e3a0db4132524d835e181402d81ed05a60c047e4924d0122001427981451006232443d9246a49b016c926459d8bf246ea27bd03d09ee170c2ce8607238b4a74317902f0db2173c81f459da4de4714935901503ee408c819904500b216742cb924310fa21d444e88d910561f5c94386e3254d4a1e822805905c23f24046802d02d23e3a937c5c30c0a4992935c6092535497e02d9242a45f1dfc3d551c5a45e181c8e2525385fa0bfc1a951c5a38a170c943522fa066016c2cb922f0125471681f85cf205e0eac8e2860724dd471681992530c0a4712929c05b207e173482180930fbe216443f9243208a1bc42cd85970fbe1f7442c889d10fe20ac1f2925f09da13cc935901489ef40f427b9252a52f015c94b44f789ee17649548607250d4aa627b9283208a176403f903300b617f495085b30c1240540fb90230db218d421d924310fa21d444e88d910561f5c9548327011a00a4016921d1f1e11fc09783dca553069c16992a783c24a961278280a547236c45585a2a543176494352838bb2181494344f789ee181c94e902f00624a8480a80590dc618bc2ed928320854a8627b860725354a7e3ec808ca53b181c21386338bba18ca94dc1af03d6099c7a2805524ce17742ed902f20864a5e0189283a46249768d6808c89ef40cc81f9297204613dc80a925d0b6216943018605208218ec94152998dc618d2941d0450c02069c02d83a5248621dc43a88db11b222ac3eb85a3011a1bac018802d208640bc7c782c189be0b04391525da07e016c94d84f7202a180494c81a700b60e9492e808d005a3e3c94183e510ee21f446d889d1156232c37487490d3200c431785dd205d1a663c486b50d9a410431d8698a4bb0e943ec87df11b62164455887f0dd249741f2529985a6016c94c8fc905f64a6e822924310ea23643eb808d006240bc2ee9264a533016c1d284f325320f9292cc0a301dd1ba62d486e90c5e168c366925889ef016c1d281af0c12029c0f68fc905a60be4822921709ee4a6643a887b11b223243eb8803011a00140a25297a066016c1d281f7202a06bc30481eb2482099c12790411e8a17e41f1887510f2236446987d70fda0394001808ca52b176431751c1834e016404ac5ff2381024e049800101294a4e213862ca5230be40f6528f874600c41de528d8c821ab2945c82b24c54a0e2799282a5131b0c30186aca50f1b543175233a4661a0a942c6f124fb1dfc38e526b8e9a0c047e45253a07a494c935901500b249f4811809325031f6446d886b25022084213902f074600c41de84d124fe3e3c82282e1250705a47e4527f874649fa940c059034e1f643ee88db113a21ac41581df0b3e17fc8228821084e40bc93fc031077a48c4268874f20860b047c7527d80b2024c939c7d911b621ac3ee889d105601643ad904524f60b4c16b92730a0a3f2293dc1a703be07642fd824f20821b243ca86aea4d7181c0d7926b2046029c7e481ed00ae0b4c17c8093208a1f5c27a88d90ffe0514082927982e63e3a93bc831102949d610d8352a4e7181c1d683f70e9a109c378902f24da410a938d02f24df109c1fa51ada35a21aa936c03124611d3e01883bd2462132c82185db0e9d49ae3b090430bb6499a934c1a70bfe0b840ef5253a4a640f2933c60924cb1b8c3175263834e18040ef52618c12029a92dc6050c02069c1d287d90fbe1f7492d88db10b2227436688ab10fe20ac820925f0c761ba42d1525f874a069c30081df07ca0b4c92ec4ed0e99496e30081a7074a1f643ef87dd11b6216444e88ab10fe20ac1f281dd09da093c92d874ca38b40cc02d9045238a490a92bc87d23ea0772929d03324a6495a92dc5b70dd21ab42d192598c76410292bd01500b6024c92ac7df10b221fc8de5253a066016c049924d8fbe492642c887f248f490c8228609035e491c7e4830103d9491e1d284f307ca17e49209040a4870e942fe84f107c94906134919aa0cb01340bc465380a6194c745806f00d601b403490331f9240548328f450816) (ReplayFast.packedGroup 6 0x4892953d29b07c613b4745808120660e942f9805b07ca21d446c87d70eba410c9328f8f01021d5c822917b205e47fe01880908fbb44b41cb43e3a5363a2c04087570eba411482192a7202a17d402c87dd1f920bec8ff861120660e940b48f8f07c649923eec0810eae41143ae9043254e405402c87dd24ca02447c7803122f640ba3eec081254e40542fa87df0fba216444e887f1056482c16991ff0c2240cc3ffc3a50ffd4a9e30982f923fd4a8637985490222132294dd0230ec6020294bc10d0a9147c626e91f087c71f7c42c887f07c54a4e30c8441252313cc638528b89aa0ef61d183bc83bf069c0ef4699834e17d434c528186da0d4a92bc1a70b3a095c92b523d8f2a1d1a91dc0f7011d07be03b81af060207ba329ce8b0102005c91d923d0ca549fe2f0928485eb015c93282f5248d47f60d791fca4f702045b6c1af16da0be493cc757208949960168090a493016492481af2029492602c8057202a3f248fec2f716d9478e03a916aa2f71bc4160c5e7058140f630992909ddf190c2a44da180f645a26cfc7df23c6189a466c4ff2501232e1d680790a0a0fda463c06323f923162b184e490e31b3431848538086026a3f4c8d90fd1208e46988c6810302041fd92992079200e416885911991ba6476885306650bd640188c90fb5020681e80811196208c03a8f4500de3a2c03c8fc900f640543038053253a40bc94c83eb05ea411417084f524ca0e8c2e187b924f10bd61d182f50db240fc2e7927f10e221ac46d889d104a231445786e885eb36846cf862f0b5249243a680f705e20bd477782370505208e03d806f1d1601e40299015204607dc7e482d7104617fc2fd904520821b348bd902f006202443ee889d105649ea8bdc607250d208e0fb82d7034e077c41188d90fae0244018929d205d232e81e917b02ee232a938c10524d7134401d8122919740f44658080a4b70dac16752558de21d1a465d17b02da232c80a917b00a63f248198601074a13cc1f2887b1192200c0b98f8f020a051417090450c0a1b8c94d48cba2f6014c03b80731e8a3f243049033253613cc35a92550d9a1b640b99041207e3e3c2fc859d0c76041443e921b113a036c46552559f923a2c2799279005a4954046521d89e6487292ac7df10b221fc1f0c3a507c1494e2db86aca43b0e9490e48cb91961a7290ec1f7243949262ee85db205e4a5c821521d8c024874922c2d724c502060408e8b207a05dc8bdd17b20450fd61d68607085e0fd2275c1af16d9139e273852f09d50f6e1d583daa43b47d41f251c58b4e1ab28bdc7610eb6410c8228fdf8dc62c962ed88ab8c0a18ba404c53f0a72141a3ffc4f307c918ce21a86328f7300ec2688105077a051443484f791b21ffa040d03d010213da130d17b01d5020604082610c0e170c8e2469985ae077a287c3ab0092496a130c2610a1e40540fb90232066016c34c9045248613c40b9816d10f63e3c7e488c9020a0b8440181448d33016c04085c30b36165c30292830c5e40fc2e690430de205b47e484f307ca21f443d889d1192232c401816d1f9218140b986991f1e1d24082874f85a60512287d03300b61d3a130d0330a1e408c93582608a1f02042e18261000a00b47c79267202a143c592426180b6024413087df24924052130c05b01a349540484095834e0252042cf4501ee3bba040c0d1010202141308eef01ee4ab47a29015034e07dc81187b90c0e4a7481783a31fbe0b4c90e90450bfe22ac127826f03c24104412880911b618bc43586d90776118481f48ab87460a0436c903f08c20eec8ac88aaa43b07dc81181a7250649fc81f887108c2227445f882b1156093c13781e10bf64102455c28104f61ad4366822120821fee31d86608f73098477780d1255a40540fb9023034e021404090330c020e940b9816d1f1e3f24279810507ca21dc46d87b90162002a130c0d1010a0204130901503ee408c45587fb243920261d185db0bb2410c81f86eb246218ec404521da02a41142ff929d205e0e8c0d38fdf05a6487412781e1104a236c43583bd09a249e290ec6e305013f7e1d18327053605cc0b68f8f1f9204142688fde8ff70344455929d205e0e8c3038261202a07dc8118085010236846cf9283207e49fc438886f113a2324457882b11961fec9228f450dd218bc14185db2086133c9298327053605cc0b68f8f243a3f22929c2f105ea08da374c1a70d6a1b3482085fb04ae18ec37481e10d360b4c3c48748a48b4a7481781a724b2093c13790410bf607841698327053605cc0b68f8f1f9204142688122915703441308085010240cc80a8601074a07dc81181a702e605b47c78fc9020a13cc92283e5205e21dc43e887b0bba012446d889d119222ac43587b91196200c0058145013a0b4c170923d208a40fc30286e90c5e1a643a45247820a051290ec105024509860d7860903d607b41c48261248e36846cf925305da48741a95253a08a1d6c81152478c1206bc0f5826103da36846cf9253243b0904901c6e305051d3e92090410c1206bc0f5824f00fe40cc95092470bf24a9c81f40d181a2015c02a80071f923d149458eee81a31d3c82292ab202a034490e92af1f92480c2ff81a703be0b640b6902281a34aac80a80d120661d3c822927125263d1490185ff034e0774127825720824ac63668280a527))) (q (q (ReplayFast.packedGroup 6 0x1740409291205a3bb47c683a3006e027c22c810509a20ee443487b5133e26ac80ec5631deb138c29f84829dbf4adc76f430b810218cc798816b06164ae2775c06d205d308627984f520752946440886c861702043198f3102d601bc18588db02e205dc184924b00ba308452880f91dd61d6477a4c21a09a405c1708c2094a3294480f8f892056403c1d185c905c24aea528ca5120223e1c80e83a30b920b6c95dc4f50f71294616b8a50a4973f2c7e187591fa13cc6798806f11b2492a319c16b25763cb431992bf1e8e4ab49488f42a57f05dc3b18f3ea57b0c2c3ab8f4c984313d461052bba4c218cc0b58081257331c495c92b709e63b7a95cceed256f03e453452b583f20b5c2799042a567137c88c526180de461a904d20920561d5c81246338102498431992ad255f10147a152ad80de2362319c85300de49840b58081255a03e495586050c654ab62028eeca5574a14202903b09ea29e2953c58303394a8630185dd0de218b43a687470d420e3444d81b306054a6e2029278a52710148105285880a3f1a930c08124c201bc470527b889602b293ccd9b1b3a1522931d1f9001544fe1c4913ea4c302048c388e0a4bf11648c55257a29a48f2925c41d082240c23fec0a508de1ff2924d23d0b9200ec459915d077949162f991baa47b17243135229883a3d1a90ed1bd23eb47d491b521b88b2454290bc4d1054a2fba892d125237948263ad8763209948163648634a403451443551cf81ca48240ee51498d76095c5e2512590fe20b40ee502f84d23cde3078f389e631044202902c91db334400548e1883a101481a48db8c2a0fda46cc60707ed235e2a88f3091a744ac95048d18c26473a464c065243522be02c92048fdf0d943f743bb87460eea456c5f924ad1a762fc869c914b019c90e48a38756480244ec073013521c6301887091370eac9144899874a485a44bc067248912ce0d284b2912b1da479b477d8ed21df20dfc1a5037d06e60d281b8837b06940de43b787460eda1dcc3a307710efe1d183be85cf0c4417341e1834e07820ecc1a703b10f961d283e483bb069c0ee41db834e076a3c7c76b0f1d1e463b5879091271da489248898ed245223bcc7690ef10f9e1d283e68ef71da43bd47938ed61e4a433c417205d204643388108feb219c3fa4835914a20d242cc8a511451efe42c87be8f8f21643e347df90b21f7a3e1c89d0f8521f644e887c900b227440247e7913a1f9a441c8d1110520be468882e8fe323443f8484b91ae212a419c8e110650cce4708332908b23b4422484f91da213a145c8c90515111e46984469103234c44447e391b61f8a2bcc8d90af11ed646c87b48b4722bc2d14855915a168a2bcc89b0af114ae44c852a908b224c2954835912e14aa419c8950a55111e440844686672154199428b908a0a2a108c83304211efe41a821080171efc00547bd8f7a002a3dac7b500151f0e3e1800a8f8f1f1c00552358efe178491a52398c1a0fc22cec0610b3948de033926286170eb418551f3881a497a168c3ad05a1472e0d691f28ba31dc48e541bb8ba206ea8dec06723793f860bd8fe08ffb0ebc3fe507383fe41ca44fc3ab113d12de1d584b6814f01dc053411582fa045237ec7710df9087e0d8821e83d306bc0f4444f875e113a0e7c1ad039d07360d681cc839306b40e441cb835a072a1ebc3ab07ad0f761d583dc8c9b1dcc32643f7875a0fda14cc1b3053113261d884c8838f06b40e3419d82f606723c3c76d0f0d446e1b4911a87b30eac1ec43d587560f52180c0770601232e30888caa44b01dc930521f80e648da8bac3ab22e944de2b39136a40311d41ec51fb868e0d0418251ab94461cc4519517b897a141a8bcc147004d45de30a81eb80da06bc13381eaa24710a48c1408181024a6a822c18f01d9410e03181a7248e47ec9005041882e489281fc611230540ce0379182a05f00ec91250238c1a460a80ac06f22f13e3e32086828a1f178c2874f45850244841414e8b8712448a5b6c06d0ff120b642c882c8d3307e434c48b98896121a43ac2ed06a50eee01b80bd077521ae305923c8fdb46ac313408182ee0202180c1af060245da17ad2390c4d02163dd88768103020474582f50406408c042805b249240ca329c4432305021617a8e8b0102080c81181fb202a2db43298f8f010240cc2f983a51d16103c45c84ed07ca21e446987ed10ea23643eb887711b621ac17a81fb202a080c811902f00ee01cc042850d1e8a02347e48003207b093c072502f81023a2c17a81fb202a080c81187f902d21432329c081206617cc1d28e8b081e22e427683e510ea23643eb887711b621ac17a81fb202a080c811802d011a02143fc9278810b020474582f503f6405400680730ca6021245cc0811d160bd4101902302da22e27e4c1af05f2184c0f448b991723f220f6c1af03da07ac1768264917302047459033081e4a4a3fcc1af20790bd6745808108460bd21f1c07b23050bd674587f9202a016474583e325364a9c3fc901509da02043ab875d208a410c28286f11f920bd47c7921f22f640bc2e48031249640fc2f0877f0e3d1fe6953927b25350bd63788081005a499417a81050fb21f7c16988db10b2474443587f9117241042f89225205e4a1481f85c50d6e189a942c5e7250a1dfc26591eb0536048a912c3a30b92) (ReplayFast.packedGroup 6 0x43bc2f883fb085a10cc86b90c51e9b3d347c5d1890ffe3dfe0b590089e9b21a44338fbf0ec605d48544f4984de03ba7a1c0690d7643bc7a0c26f24b13cb62fa8f411e5a48f27a0c8b31162457488a88671f7e05d40b390a924aa402279bcf2306163cb635a86bb237243ba793c17721513bb62fa81fb03b9122e02c81fb24c912162428531091521ae3ca92008f7300ec955474f8c02019c88a924d03b909d613a8f36894f13cc7764159804e0564075430ba4ae238216dc4a700da1d3c16d91691e850b6e3a784a706160fec3dc8f490bf205ac796806509e61ffc43d91f900da05c40bb8f271e7e491c16982db1e66184c7a647b9874a01b41fd860f1e660b4c0b8816b1e4e3cb403284f3248e47e443d87ff0b2e17cc3dc8f47086a3d023ffc0650ffd1d3e253874f00da182479982d31e72093c185843502e205dc0b58fc510d649041fd80611f163e4c1fd8fcf10ee21e48ae88231efe13cc659862b24cd3dfe7e68f7f0d3a00ec268859907793e4e35a8fcf10ee21ec8ae888f1f253f160b58177207629e45158fc30646297a7e1c4f31f853e2e7e28f8b207213cc7e2503b82ee0c2c3a7886b885e21ac810474f82ee1d3a81ccf3107c1200e14682c68e9f129c0368171100640bc18583fb02d61d3a81bc6131e711d3e0308fcf10f647e43a790251f963e44279924705a60b6c799861320991d3e7e7887b23f2018490487630c263e247e18f33020a13cc3a7502781b62f022e8c2950ba13f7e10d85c0900705dc253806d22d2200a7e7c0610b3a0f842798fcc9f83221c8dd4f9589be0f727a5c5af0d0530866108fc68d3f180c2ec86c30c5d129e25381771e7e1d8c3b0875b1e8e3d2c7ef8f4c894f0c2c1fd869f085e10d42539013202201840b58fc109e60f8443b887b1aa247e40bb8171201e3e1c9388315248d3e362798fc0894f1a7c02f830b07f63e348de887710f221ec8ae888123f2223c185843507f605dc0b581712436129c3718f9381023f3c768851f099e13447c48f930eb6176c4558f949da3127c65944a781023b4425386b514f23f3e2798eed1efe18147e7862e9f1b0c2c217886b02ee4082768c51314f121ae3b0875b20723f7c81d469f861602041fd817702d605c4768869f237a21e443d882323f2017c904886b1f963e34812486b8c02017c3b1875d1f863e2481484f3020a21ac0a2902705a6095c9574ed1a55a405a401d0350ec6408234fc1772412017c0d3817102d60fec81b90351f9640947c884290c221d8416b9031209648a4378886b1de21d343a390491da21e242fd82570d3e200c0f05037a412017c3b1875d0bea40847c4902908521844378886b203e40dc3a3902710ce18843c482572569454622b9150a56f4544528ca5109494ad643488c30d3d4abe3a586bb0f121a7a956c763201d4aae26883b8a43705dc0b5817124363f147c592a189e6491a94dc38d06a53e367c884f31f194a4e2f183dca52313cc53c52858c1a45aa92ac0630d3148a601d809f08b20e8c08284d10f6a21a41dc521b9f8a0b5c80f52198aba138a768c6b520921ae482382451da209fa90bc1390f7521ae378886aa06f40942fa901f1f124824433861110d21d7488a902903be1bc4169874ca03b157c240412982520452470c037243518ce19a830c8b0b18cc072430ba4c21614185803f02d623847968f4309e601940b881771e4e3b7c79f8f3d05ae1804923921907c93e3616b924691c305ac2c2926111c205c41858177007e3b7c7c6929111c205ac2c2926102e20c2c0bb803f1dbe3e347bf8fc31f8246f443b915d1f9e21c47e68b3304ae407418b8c3c9f9f17742ed8fc51f9e40b601d92309f1b3f1c810901305ae3e34438903704ae407660f8bb11da30e247684f8da0423e342ee85db205a139c166921720712386470806d06163f4601f809a9ddb13c47e848e182ee49842c2816b02e223847968f271e7e3d1c79e92b51e85231e27988c691c323847e19291204123864708c711dda13cc8094eed80ba0b5c77681f9206a3e448de84f31e6321ec8fc92469ddb0b5c90e8763206923863b18fca91b30b5c90e479d89a249222c2c0811e6202042c292af00de236491445858616143c01f816b010205c40bb926111c24a4c2ee83db07b2158c2378edf0f3a12742c282cd0dc640745aa458581024984470816b0616143c01f85dd07b60f642b1846f02ee3b7c3ce849b2526135c94d858524aa067c2be8acd15263bb418b8309158549565748b530b06313c7768317061230ba2c2c08124c20c2c01f88e10bba0f641ed856308de135c94d816b0a1e05dc76f879d093a126c94280db0b0a15f477692550612492a92ac03f0102238404d8017019209e431a524b978204fc5d2501d980a0c746284585831e32e46588585178604fc3518391185e3b4676882769dbf01b404d479d810205dc0b88edf2556407447084d725364a847768583124e1e7276fc08102ee05c476f901d859a31949494edf89ae4a6c2c78ede9ddb181492a4edf9212063c47085dd0b0a21c43cec8e12556181444d86f10f3a19343a68ed1868e0c0a632ca47063e297a4d5c293022918ce90387bc861718cc0b580811e620c2c7688f411e5a11644d58f4309e631940b88f2709a2407463d49ab80de236495e8f46861702043198f3102d60c2c95681711dbe)) (q (ReplayFast.packedGroup 6 0x514766840d083e435c87186071efd4abe0a28ecd07f608040f990eb20fa4abc86b807b10414abe0a2840d1d9940f60a28ecd0056393472492bb21ae4abc7bd805501ee02343ec87d70fc61fa481e90eb03f6080c100907d2152413c961c07b0c2a07b4960c23b0576071a81ec1451d9a03dc04f80552582413c0f9907d00f640f48cd52c18c0e0514766802b0bbe072c11080c308a24afc862845921c610ac7bf52bf884e0f62957c1451d9a00ac95e90eb255e438c90f80fd20fa07cc02c81f7209e023485485df0fb207348ae82bf21e24a7491890c4a57b01d40a28ecd03f641f41338f50a57705147668e4d1c924aac87192ad1ef64abc87581fb0406080483e90a9209e01cc13387d51e720bb417985a5257307340e582bb256b08d41a952af828a3b347268e49243e41f40f981f7209e42a42ef81cd039608ec11a82b106a609ac1f952ad805603dc92052ab8bf2016c01580fd24c748a48dd524da1de05147668e4d1c924934827820103e607f401790eb20fa42a490f86091ef6498c110824103da01ec86b8fc50b3a21dc8c9924101f6438c372828103c618bc19385c3053606fa7e2c1451d9a0fec20484031f89490602a9240a4c70514766924d209e080490190eaa4af1b94141524d828a3b3493190a9249a41f40fd9256a4c70514766820324af43ac92ac23d202949367268e49048f091c11e81cb0e4216942d382b103da099400b81e9043e0bcc1a952418b3a48a68d3808c848f0aec123521b8f6a1f84061521188b22cc217ac2f52375482603182d703bd48062f481cca3730a341c48306a0e714b428550498b4a460a81dc12f221d40e60a58114a02b177c0e54fcf89a20ef2123c247038d3f1687190c51e6f17744514f2d89e610141f24a518bae459c8a983bc87cf3ccc79c81cd1d16072a0f5c5eb039905161f3907d00da05140f58f2d218a105c1ff90eb08e33d3c86b41eba1c611c40a2c3e720fa3bac877806d03d63dec52890d700c2167443c9207028a3c8c04f8fc521c603e4072824f0faa0b4c79b4fc587ce41f40368f2d218a05c47df81451e4600cc0f58f7b1dd643bc52890d70b3a21dc8ae84d120820ef487585c30c123e4e21b8f7f8dca18c2796c0430866026a0a2c1eb1ef60f9c83e8eeb21de294486b859d10ee457403681711f7e00fc04d8145086e10cc8758867218905161f3907d00da00fc0f58f7b1dd643bc52890d70b3a21dc8c981711f7e438c79688c721d61aec0b5817720121434854814509e641cc1698cb3209e1f5413c8f4d8bd6072a796cf2d1e6f3dfc0a2c1eb1ef60f9c83e8eeb21de294486b859d10f647e40b88fbf020a0512796c3e720fa01b401f809b14a20b4c79986090871051603084f3028929461f3907d00da2944791803f013610bc79690ea94a30f9c83e84eb05a601b40b88fbf03d63dec04f803314a210b446d809b09da010c0208157218a413c80483a3034a01740829263028929461f3907d1dd643bc0b88fbf03d63dec87180f9202a10a421790c521d6219c22c86bb14a13c9e11e81ca87cf05ac79b90eb20120f9c86b83f580de0fd21f3c1711f7e0f9c0f58f7b00be18043ff84f310f647e492382d71e4d3cde79b81f903ea3d348544085820a027c01983a5010a1ffa79bcf371f171d8c8544f3783d63dec0b88fbf07ce3cdc7a6d04f1e5e3d263ae90f09e6f17d402f80390b963cdc25982211e9222c488a81dd049e09ea7a4c6271e871ad41414f378bea20648c9911511660774313824f10a71ad414047c78082071a1f3c3fb07ce43ac205841721ae4314037885287cf11c487183fb03d63dec02f81a702e23efc37283e7218a0ffc86b806f0c0e026c3188041007e176c8278f2321e20a9c04f8f7f0e9f00ec1d1810511da49c21f3c47121c61b941fd81eb1ef6017c0d381711f7e010c2ee88c7114618c4037806b1e4617bc86b9009013e00cc1d2810509e61f1c43f83e688e30fec20e840521d6435c037882083d73e2c034874f03d6431446390eb0086026c21490d71e6e0fec0b5900900ca13cc3ff887b23f2491c1698177215207e4238907c83d73c9c3a780691c9a39247a1904f00823d2487581f920fa07ac13385a50faa072c0e6828d047608d41a9838b01e13d260208f4907f6487c21784370bbe41f486b90e30396180411e8f2308b23d347c5c1711f7d3d363dc8f8b10d13d263a7806901360104827817721523d0e0ff81f121d6487c83e481d99a220723a7c06902e23efc79690eb118e431401d874f0082413c2eb817721520a840de881d19a249c47bf474f80d2026c1fd874e918f010c21a809a8e9f01a43a790eb243e41f404d842f21ae18040bb816b02e242a480488c71f7d1d3e3a78f378bde17d40f5907c8e9f1d3c7a18f3721c53d0e7a190d700d210b404d4f438be63d32796c7631e4d1d3e7e28f4921c63d0c051803f00d2026c1fd8fcf209e172c79690c5075610a486b85f30c4e22c48c4874f0ffe41f480481af04ce05643ea4f2d9f9e413c034803f01360fec7e28f4921c63d0c7968f9320fa17bc0f54fcf80d200fc04d83fb1f8a3d2487180a3047a03340e585a5078607ac8628f2d20f93f16051803f1f8a413c7e6c23d01913f160ff8f269e9301a401f8f4901353e4e01e85cb0c4e22cc8ae91932316459c228822124213d2605180691e92) (q (ReplayFast.packedGroup 6 0x1f5c88a824720fa4b1612b8eeca49b0514766802f0062413c86285eb047a4932928c1451d9a016c877800321d617c40a09251005201240238045218a413c7df85c9258a485431352c582820514766805b258a484c93252c5800643ac35a8141103e4b0e25992bd84420a0a957ceed20f949460a28ecd00b643bc0a092511ef6167443f87df255e0242123c00321d63934724823d0396091c2f490a90ebe43c2957cf7b0282051476692af21c603ec51552af800643ac0a28ecd005e00c4016904f218a3efc2f5847507ba137c7a45251828a3b34928802f209e08f48f742f58be21aec17a5251800643ac0a28ecd00b643bc2f8814124a14a2e2eb918b22ce114411091d68863177421888a2a4ab013495948a38092228a908d2bb218948262ee92bea407177c8cdc2bd039922b615188ac9eff176c31648d9828a022c76643bb80f220820f6c5d72315000e0a080031e46051476681ed21c6495420f83bb0bba43bc95590d70c0e1b8c31848ad8baa06f21ddd0e31e46051476690c5090a105490841ed828a3b347bf81451d9a000c791802b2336050487781ed218a177490485ef0c0e182486b907d115a4a2c7bd41ed828a3b340018f230056466c0a0926f11b2413c2eb92550dca051476680031e4600ac8cd8141246207b487887d90bb6464c31891670c0e0eec90190d6a4ab23648279255255e438a92ac3fb028a3b340018f230056466c0a090ef01fa023c3ec915d2576495486252bb8bae497a957c3fb255d23660a28ecd00063c8c015919b028243bc95d88d90bde181c30490d720fa22b47bd919b028a4a2c76648d98bbe236487186e50c62236487192bb255f051476680031e4600ac8cd814121de10ac86b85f9240603dc7bd921f20fa4a2e9279257a22a46240ee87ff049e45f48045203a1de17e40a28ecd00063c8c01581412351236690190c5028a3b340018f230282123446c5203a576177c0018f23028243bc0a28ecd2406482487180fd144e495621390d7240f17e490352098dca10c43185203a576000c7918141028a3b342f7860721ae481c87184312405481e01580fd2351480e3728634a34f11243264f4f851a0c1a46cc48501fa11c622c8a2883db0514766802b0122022c1fd840301ee435c9018f7a800705147668003005200bc92a904e8007000c372919b028243bc0a28ecd08e241f42fd8f4f0fae02441fd81ed21ae181c16886311ef6177c12b904f11b207727a7d0ef0bf63d3c85480030dca466c0a0911524120774804824f04ae09f47bd823d048201c48e9447180061b948cd814121de0514766921f1ef6469c04887d72312167423851a787f618d28cdc1451d9a016402a907d243e3dea8b1c1451d9a3dfe7bf841920893d3e0b98fbf255e0514766802d1e9d207640e81229e9f0514766805700061b940a090ef1e9e18d486b83fb0bf23f160488f37a34e1ffa528c3fb14a123660a28ecd005e20ac909809107f6209e20c90c500923cda0f6c1451d9a3f1420180492189000e871814121de051476681ed104e41f4304921f1ef6015407d82ef01261f643eb915d23121fa42ce90d700f6466c12780e5000646648789231218a109c5134827828243bc0a28ecd00b217ec46c8f7b01f6095c0ee88271056481c90980e50006022a46cd0ef0bf6051476680592152050405182ef22c6236486b8075084e43140188091115e1f5c127911501d648240cc900891b343bc2fd81451d9a01640a091bb11b221fc804882d033201c40ee824f01d5458e8b1819900e24722892c24f2249480e03a8820a2c70744854900906120b5c58c42ef828a107c76641eda1c6458c87781451d9a39347249203047a0904827802f05de41f4304921f03da3dec86b80fb24810bbe0a28ecd21c6458c901823d209e00bc110814121de01642fd8091028a3b3402c802f0fb21f5c8c991150372077c14d82eea41f181c213920ea49b05147668029005e072c82741ed80f607b28b1c1451d9a10547bf90458bba431281ec5fb00b203ec12b808f236207720a0d0ef028a3b347268e49207a0034014924d21d64b140a08f230092011c02290c5209e3efc0f981fd0bae41f48548609243e07b47bd824100aa495c87180fb011a1f648ae8fce87e743140a284191d99050692690eb0052003400781451d9a4a2c83e81f30bf607dc82790a9009e012c8628fbf02824a2c83e916321ae17ec0a28ecd00b24ab40468f7b0fb21f5c8ae9115246243c415f80ef049e0784177c2d3064d05060a28ecd03e6413c0258fbf0bbe07dc8548059001a00440078e4d1c9203f407b90e31ef61b941f98283049e09ac10981c104760d4c31785b105320b4c17781e1201220a408291f9208a0502957c16d2011458e0a28ecd0c0e458c07e80f721c63dec21582d0a2c705147668059011a1f648ae916321c611643dc528b828a3b3490f919b1ef6093c02a809f01ee02343eb87e901c94936014800d001e051476681fb040241f4827804f0096011c8628fbf1e46106c92690d7028a3b349568f7b04ce03ba926c5c9028a3b3420d8201209e080c85481fb20fa393472492bd0c2a3dec0f6805501ee08ec15d808d03921f642f4915d251643c281ed0ef028a3b347268e49249a3c8c81e92af209e4b1487581fb0406103c83e90a92586435a962d2af209e4aee2ef8f7f87f6) (ReplayFast.packedGroup 6 0x1f5c88a81071e46022c02680b520fa05147668f7b00aa000c72485f508463bb40ef8627049e06e43ae86b5215243c42f384df05820f742d885b708fa11bc35587990de5041e045804d020e43ac0c092b31e91060605a907d028a3b3408390eb0bea3dec0fd83fb1e861f5c88a805503be06e40c090a885ab16c492941b9816a41f404582d702ca40220c0c1730115041e0a28ecd020e435c2068f7b01ee00ac05a907d00aa48a48de41078bba022c0018603009a109c1ed84d9020e14e441083f100f2142a083c08b0bba013421383db09ba4afc0018603015e3934724848723e21b2c1f8857b0971038e01684191f9d022e7df81451d9a0f8485480b520fa07dc0168f7b00aa0eec2cb859b104e438c07d808b0fb21f5c8c9911503ba077c127825104aa0b54083827f0442038c0dc904e820f1b4400140e3828a3b347df802d016a41f41f090a903ee3dec02a80fb01161f6c44787d70fd21f643f181a71c96088411e8f23013e030c3dd845108b2114c22d8181020e046c862885722ea14ac1fd80e30aea15c428f48278776165c7df81451d9a0f8485480b520fa00b48778827254a22ba429c85b073906e615081b8904f43bc1dd85c300060fec92690eb0c0618c21ddc3bb21d60f847c543bb90a6438c7df90ef028a3b341f090a9016a41f40fb802d1ef6209c3eb91150502093c1dd4827828a3b3402a88d9012203dc1fd88271e450eee05a907d028a3b340fb8f7b00aa07740ec860105ae435c804842b077543be369800290a73efc0a28ecd07c242a405a907d03ee00b47bd8055000603ec0459213116e214c35a86cd21d617d4210862690a70514766841f07c242a405a907d028a3b340fb8fbf005a3dec02a80fb01161f5c3ec885321d6000c301918922ba46f486b8fcf250e4312429c1451d9a3efc01680b520fa0f8485481f71ef6015407d808b0fae44549528eec87c305147668fbf005a02d483e8f7b00aa0f8487581fb0bea108c24587d90fae484c8ae9115116e410477690c5049e367c4298626a08b489c8de4d9f8b86172c2e3904f1b3e43c2266c5eb09990f8605a907d028a3b3479b904f03e600b47bd805507c2458c04845a18d96438a1f0d16300061b343ec915d028a3b3401683e10b8617742d04f3780061e362ef86498d9a467a2d0cfcf2189117e025920288071bd414c43e38bd6013c1f342f39e723a2c7994093828a024c76642ed8bd6013c1ee421f90ba0e6a0c9c5cb032502d6001860f028a3b347268e4904d202d479c81e9002e00341f186cd21d6080c10090a9209e0bcc17692c106a608d4324821e87c7000c134860f238a000c134860f1e7200340f481451d9a393472483e121d6080c10090a9209e0bcc17692b887c3467c001415ba3760f8407185a1242d02d600182690c1e02d487586cd233e000c36691c481e7051476683fb0806411431840b58006183c7bd81451d9a02d407983fb081e0f8c86b40f3828a3b3402a8f431e4603cc0a0d04f020700bc04840f3828a3b3411e8047039617ac8ff90c4816b000c134860f028a3b347bd80550fae462479c807b21ae103c92240078b6e169c3914003816a000c87590ef028249443c6904f0b9617c4003862702063c8c35a81451d9a00ac79b87d923264b0a05ac0b52012001c0ad907d00ee0514766805500b63dec86b826701e5001e92881031e4605040a28ecd116e484c00381451d9a05040818f2324a2117a0adc1451d9a43bc0a0805924a2040c791800321d61e3482785cb005617c431386b51e6e1f643eb9193222a12cc110815aa477099c13e4f438056015491d478d8f1a49440818f23028205147668f37000f001c0494f37a4a2051476681031e4600ac0a08090816b49440a28ecd02063c8c015814100ae024405a878d209d367e02785788f1b367c3c690c49b3f1f648ae9251028a3b340818f230056000c87585c91f9e48c47df90f1108f012c16292008f1b000c87585eb009e1d8c3ae90a921e215e615f81cc899b013c1ed40b5828a3b3402b925102063c8c877800321d617c40a085cb08aa438c05a90d71e6e050492881451d9a040c79180570056024222fc02b2429115601585f101fa1aec0c9cd9f011d02d600190eb0b9606940a28ecd00ae49440818f23005643bc2f881411c9602443ec87d7242645748c988b7096606f43138223044e0a6c35a87630eba43c405a90c5084a3d0a05ac3a31f9e462c1de845508be02d426685190a221ed408482ad108e211437481930f1a15e27a1c1451d9a49440818f230056050404887d7222a3d0c3ed888f230e460c25c84ed0b6216942c387230996147a928c00321d649360a284231d993d0e00190eb21de0514766807b00ea41f49628f7a8207000c87581451d9a108c081481d903a06f2081c1451d9a040c02a8f7b00b241f4029824784ce4962081c00321d6040c82785cb249a43bc2f88141028a3b3404887d92426464c45b84b30c4e08847a1415b800643ac0a28ecd1dda093c13f4103a49a05040a28ecd02063dec02a80910206091c7bd4103808e06b4926925121ae0eb400190eb0282051476680a300ea009c08191c9031e4b1c04887d7222a13dc95784ed02b6050c80452c7828a3b3402b8059201241f40ad9168a55f01d40a28ecd01de45ac1278615255d091e0a28ecd00aa011c00190eb21de))))) (q (q (q (ReplayFast.packedGroup 6 0x142a6a2cdab040238d2689cd131a8a03dc07c8cfa9a8b335c07d8d209a27336c68980fd1a894b3e0bd81a0a59b1024903518d881633da476c17b2319048e4768122a573178c021843325714b2e1d6853d0a6a150c0b8816b02ee138c6b085091afa37646ee84d1259313cc4f452898c824a22533c17d02fe0eac0218026946f299c0608a36a53f4a7c08dd15d0f76046c1dc52c782ae05e28b8d1710d094b0e304862ea22f445c0ee52c1881a10646fb41cf8096073a95fc6030d51106e95f841b084237ea95fccfb082633ca914c05b07c922669148898a3bb05f40bf85bd23b94ae623983d8a56707f404852a982fa05fc95452b185b22c2a957c05b01fa0232940d281009e010c673528199e601046cc526f80ae491a932c3790735496630a807b07c5495e15f81c8a4a703040c546718cce19c42e0525187620eb4284524f8bc61784270485190a2217a926c7730c8e1522918c4ab078a110a882c4ab0cea159c25e83c1220a13848798fd4a44f15bc3b5855110650b1625e84e2839f0b140e7521787560ebc24052118e261c642e052038b62169439151ff888610ec303916aa38b19d424451ad8aa243c27c5c3811f15458e2a890f122ae16223fac7f5114d4416314832b87d210e2119c53f0a72142a117c233065608ba878c3650172062a80cc4b909093a3e747904703f640620e7c5e9039d42a63a190a897ab0c7c18c8bd4a1df237c23e50eba1fa1e42871c7090e1631fa86bc4c502294316349907ca153055c183507d870e15dc3c9504f8bca072a39bc1170e6d40262ab877a906f1bdc26440938df2024a116c6e9106e08b27e2c5e503913efe19882aa9f1715bc21548958aae22522d0c70f0b4115f62be81e683c7078c8f34f7b8ce619a42e04f4986f61f6e2b987da9e831bfc88d4f3786f61e42791c31d23213b36474847c9c9b0d8c387877887c315d41c3872f07c211f2725c6930f25367e14682ca91cb14e424348e38bc60f6a41ac83511cd23663f9877891931ca409a8308915f15dc21848a5873221d688e877a90af14fc24345a186c616843bc48438bce0f62413c4c102291f6e39787908f331884360478d897a142239bc6ff05951b4e0e982e48d971c1c3848bee8d570e1c88287908d3318441f845a191c60ab22cdc8ef11be222226ec4bd09c113662a987070ef111f6383911a88b745043bc44538e6e1e42218c38108571cc43c843f3824206321f0d1410f210eee308903285df17a40e442c1889e152213ac8e51106119a130c5e10e3e16dc341425d8096071a12ac5df0391094603c9186844f0e2443a82768373177c0a2c04103950346391871d051a4a02049c10b0531022e0388260800b172c01787d90fae464c88a84b3037a3bb41af820f0bea0164776825103bd000e049808b01a6000c34681451d9a392c083907d00b20014827802f01a206e403a8255011e1f643eb9193222a097492c8f2304ea43ac2fa85cb09663bb40ef81bd044e088c128c28706fa094213ac003011606e412e807524b23c8c06881451d9a041c83e805901260014827802f04aa023c3ec915d01e610ac213921121c50976001826f01150956001808b04de06e412a90e321de0a0212ac08b00ea000c0a28ecd01fa3d0479142518666210c12e41b9a1ae000c04580d1028a3b34002904f005e041c83e80590126493c001808b020e41f430080d1028a3b3402c809324ad03460458003028a3b341fd80f321ae103c06890ea81e701d481140d18006180c0a28ecd08121684079400580060514766800501a20fec81190d7081e102487590e30c06177c365863081a306e47df884721e2051476680030116041c83e805901a2435c002902304a21d748754251812605147668427218a00c493792308373034486b80030c1a06e4862825121d61b242ef862e84a3051476680030116041c83e8059012600b493291ad208106e600280d121ae000c811804f0bd6109c0e690eb0eba43c415f8f8a81a3000c068878d21d503460688fbf108e3d22068c0030116041c83e81451d9a0164049802d01a10016001808b020e41f403a90d70c0205147668059012601c48048f3721d6103c0dc882b03ba093c078818f04a2001427988c884a30514766840f0c0201640498fc4837321f43ff40938116000c083809320f9041e03982748127022c00181451d9a07ec875826f2561022e0a28ecd016a41f4045809303e6041c025904e8127022c0b990a9037205147668f7b00aa024c862803104a2023c3eb9115016a41f4001825520120b5c34c81d921d6093c958425582ca022a128cf7b028a3b3407d90e30b2a000c0a28ecd1ef603ec87186d3011606e404990c5006202d483e805501221f5c88a817302ca42a480488a50d32435c875842b097106e61f980938116013408380928303172c01785f500aa1f643eb9193222a12cc0de8eed03be0a1c1af825104aa050637488370461041e04580b520fa051476681f303ee07ec82790a9240643aa049c1071e463dec0a28ecd028243ac21890e301f60bbc04941418302041c79181451d9a3dec02a8423012603ec8718475019e08f40a040938126060605a907d028a3b347bd80550fae445416090eb0bea06040ef8d9f037242a2160c7d72312041c79180b520fa000c2ee843121c60bbc8de90d7084e21c20c0d213116e) (ReplayFast.packedGroup 6 0x99c16984ed1a76060602e924681070cec1a482c71b0a35a46f28da31a4a04141508dff0bae35a429a854309c649ac26880831492207c05c81be827705dc0be833b0a6a0d242a1817f027635a46f2811b058e368c0f882a11b8a06bc0368a67004e37fc27184d112e1056e21c809a827705dc0be817f023604ec0ff81f51b6e06bc0368a672596009a09dc54702fa14f429a854302fe35dc6ac8d9503f236440d7806d14ce009c2718d99075a494426892c924f104de12b924b1551046e02080b281cb05f40bf85b90b76009a059c23f209d029e2f48578812b1754153881c800b00144768e26805709dc13e4005800a34a404a80490166046c04d811b0166029c6a580e51c3202541a6834300da37240158e310bba21c4720827704ae10145d8402b816601b46e4811b01ca38640158da7080e07d4599411b81ca386429e80b3012a00ac6d38543086a38c408d8a6700da01ac6e48d890a1207d42798b5082370fec0538d4b01ca386403080b3012a10d471885f3237621fc416802b1b4e05ec0d78909124e372406d81f503b9039604a80051a520124059842900de4aa48c140b39a06107c04a83ab000a34a402480e5016a372468180b3014e352c02a80fb0056369c0178cd5011e40f40c08e411c621834366928681cb029c6a58d0300aa03ec0158da7005e386420480e51bd2498c2fc86010bfa39046e48e4904d23f22072cd031c3210240538d4b01f600ac6d3802f02f607f48d485f90c0239046e4826915262c1c06e80e4816b05f40bf81af00f6009a04ac48d0a6a151c24080051a5205fc04a803f0195025670180951c320ff40538d4b091a340c07d843b14d102ce01580b51b4d025624685350a8e120470180a71a9600ac6d380051a5202548e68221007e340c07d841500aa02cc05ac1f3040207f46e48e31016a37a2059c5d7007a206c8b340a78056369c0028d29091a151c29a817f02f6025411080b300ea029c0758e030902093c1378267007a175c8e68e411b9200fc2fd8d0303e6016488b9166816700ac6d3914b00d2340c0398dc903e602ca07ac26f01e102ce70c860100ce452c0348d03081205ec89280f0814f001469480490756123404a802b1b4e05f40bf817b00ea03ac01392a904de099c13c8e411b924a1c71881f50d76252a04ac5470a6a05fc06780c900921202015c0051a52011c0bf8fcc800b02546a5811b000a03846e44005814e340c0e88005012a352c01592e10bbe02cc03a8e19255604da059c0952296352a015c005014e340c07e80951a9612342a38535015e121c0be817f0056140c2388e02805700ac02c808f0fae462488a87d9034e151c29a80af090e05ec03a80711c3236241d28601246e0f9409f813b152202cc3dd408b80ea1102002c0a71a0600ac07e809519aa369c0458e31084208042e580f51b92016422a8005011d03d604a8d4b01c3099c07a408b812a352c045921f1b91022e6d380e11c06046c1a680af067609340538d0303e6022a08dc0a7083e340a045c0a71a06016401580fd012a352c24685470a6a02bc243808f0fae44548c48a3702f6109c70c8601246e3cb41f281dd05a63624276824f011503860538d03005603f404a8d4b082a4aec439921f0fbe372402c81f3011d029e04a8d4b02fe05ec8864095812a340c07c853d0a86029c037806b1c3236242849290814f025468180f9091a151c29a80af090e029c057834d02fa0cec0bf8a670a0626bc12680c112ad029e701845914dd025604a802b00aa03e404f848d0a8e14d40578487014e37a40ad8e4101c245743f1819303b2080c718845f1c060e8c22c8415135a462c06185d30236088472281cf1ad9117e8ba83fb084e490470c41d9891a151c29a80af090e05f40bf8b4108b2380c8ba850307f601ec9038e18832702bc1a6833b049a369c0fe8b4101822c0a0adc095005603e404f841f01cb09a402a902f25ae01dc70c8d89074a02343ec87d723121fa40ad40b5a44a182429e854300f638d2053c0f9012a00ac29e8543014e39049688e1908124902053c05501a6107c3078269014e4b5c7e48d891c32226405a40e190ee1fac02a80e5049e4b5c70c84090b390256015805501f2027c24685470a6a02bc2438dc9034e02546c480e103ee4b840f98de91b4e117c2ef8d6d03b204142c283a325ce380a070c41f1e8646c404f80f900aa37248e78e41012a36240158f430fb21f5c8ae918901c246f470c81932416165c7184193849e00ac24685470a6a02bc24382d305ae0b846f480030b2e38c44708e0325ce369c0c986b5247d4b9e29a8543009e17ac176925f8af20734324c2bd09c9165e30686cd250e18bc70185c324bd02566e4802b00aa4b9c20f8f430fb21f5c8ae9189237a38642cb911503be0b4c04a45978b2e17d42ff8e311c92232c213925f1c0502563eb918900aa05f40bd91bd1c3201e40b185050006025432451cf84ae17ec8e752e79b9207dc324c16d1bd1167e1fd808c83b3095c09bc6491c8103860d387e9222a07740ec80e10b3e04dc3da52e5882a49748c5419383e610842fa8192a5c715dc0cb52e19b9207ec71852df83f6482a96ec5c503f6189a07ac17f02f601cc07a52db83ea020296cc55b06d21dea96bc07b1ea14b562ad877a914b156c45252d38a7a150c968c07b0c2a47f471ad16b0ff2)) (q (ReplayFast.packedGroup 6 0x1784919419380ce0bd20c8c7ed03b905a60b48e11082237da0b4c3ff080a37ea09dc16b0a15038e00e91be810b109423991748107011c09d402b800a14f41a180850db24a0c071868d03ce48bc9418083011a00ac0b481f31ba21d546ea41699b661d546d7402ba506038c346808d047e02cc00686d9069a0d0c8a5802a81c71a7c04680830bb237342388e5103ee08fc6f692570eaa393a046c6d90bb24b0a041c6d90bb24b0c041808d19c633ac36c85d90a7a0d0c1a485431156142c1868d0f05c213d4616408d810602340b48579009602ca046c08319d61b642ec808d1156343c8e180830bb222ac68785ff0a7a0d0c2a1920f0c6a1a7c67b850707f6341c0f3806709e2490c65b887f19661a4c416873103c1038602780b2811b1b6429a854309c602342ec862f0b6249f2046c0830db2176445591c31a1d0216002808303b202142f280b3047e012c92b804f03920a6c04680e119fe1d7468540e181c2038c0b68d8481c707ec0b68d7881c303846b48e391bfe174c07140e183f6108c6ae8dd1032636ea046c005010a179411f81c90536076492b80b3009e012c273800d008e06d4041853d0686150c17b80e10ff240bc0f3850b011a073c0c88d471a6a354c69f84230327064c93641cf9b0a1d5c6c74191832213d471e8e0d1ae61724071c0e303274584938419182f6064c0d481ab12b624bc4fd836503221dac1164193839e35cc0c98d30839f073c3ab8d68839f064c3ab8d248327015404f874f1bfe1d74704408d8a7a150c28580292502337c66b8ce319b6343c1d1927109a2041404f805d09ea1fdc4f287b4810b076404183fd011a339c67f81a50326020c17b8ce301c2336c02e808501060bdc671853d0a861fe48178d0f0a16341c27a86dd11da2a1c35d8cfa8327020c0c980e119b5064e0418193048a1f8a0c9c0d311da344a042c00d00f6064c67b918d19ae17cc042817319bd02360ec808307fa0bdc22f824b011a003403985d5039e03dc0c98d24839f076404183fd05ee117c125808d00f6385420680730baa368c01792411a8a1b1c2cb408d83b2020c1fe82f708be092c6d1802f00ae14f42a187f91c7a142c0e784150fae02341fd840d11b6385220ad18923e645a470a41cf83b2020c1fe82f708be092c0e785d501ee03ec6928e23048a11e406742f782fa14f42a1817b00ee0c0417b91fd0a0e058a125c20101060ff40ec824b084610540068049205e345c6a2841b25a6366a20dd2ad039e34da20ac0570402020c1fe81d9049610546ac802d0756108c0d7854702fa14f429a854302fe02d4013927900e617cc2ea87ff10fe1f7c04680f70326345a20ac5e30756013405a841511c60f742398440882b137c3ae8dae849708041fe8d99049605cc6ac424b884608042a3853d0a6a150c433886923121d5c6d987f91f9201ec039826924f217542ce8d4483b3020c20a824b03b213da125ccef049633fa20ac08304fa06d42f280b3047e012c0238029009e072420a86df2476106c677876319fd106e3f480550fd634946ff8d69083203dc04687df10e61ee4228841b0d0d1fae02a84230406358468c8dd910ce03dc92e441b86760d243bf82ca882b09f4006902f0052038420a427d84fa33fc67581f919dd105620d84151bc2080c7114415882a1fa66a382031a75105668985470a6a120c02a87e91a4a37fc6b4809f08b20e8c20a89ad253d1fa668982031a32376422c85c925c9106e689802919f64a0466b8d0708b233fc35d841b256d15e62bc8ce719d607c467747e38dba0a0a0c9c17f032511c66e681f31b550ff623883fd19fd17f63a1830c8bab351c1008d368b2f183c134928c88bf36141008d7684fb09f422f45798af207f40fb8d908af336dc0f98d9489ef37941008d9483b3080c0ec447188e237140f98da288e307ec1008d9088bf37940fd8db687fb33ac0fa8ce684fb080c0fb8dc4849707fc1018ce683b333fc0fe8da2839f05fc0bd826701d5064e12280c88277179412581ca810705ac0b88083027605dc0be853d0a8605fc0c9827d086e10d42178509039e06bc036802708be0ff42a1853509c605dc6aa8d7f09a20cec1a481d888bf150c29a84e302ee0cec1a48d651bee13440ecc11b03b20b1c150897087fb05fc0be806d035e009c27989cc83b3046c90f82da839f14f42a1850902ee0d0c1a4830303b2073c16b81f108be13cc04b83fc88bf151c29e85350a86046c93c43fd82fa05fc4c28987004d073e2a1853509c605f40bf8d5d1b7e073c6dd427d82ee04ec0c9833b0a7a0d242a18edf013601a4037850903b209f46ae8dbf09e6046c1638d910542300213ec1d90a7a150c284817706920d0c18181f10bb20d341a1817b023621c469b8277026e36aa0eccd7903e2046c6bb419383b23b7c0c98db683b335846be817d0a7a14d42a1817f086a10bc2718dd90a1237740e7c4d109e627a44f38097004d064e6be8063034e358429e8543013601a40378d3b0a123774279860103264ae42878de11a32101404241939ac214d42a184e31bb213441ff8c7a82771b6404c8634810705dc09d80410106064c6f28da303e237120c9c19303fe07e46c841939b2a07d46db4083807e0104021802901061d8c6be8d61001a3bac6f685f1008637640149041082e21a48c484f70ffe37747a884eb22d2) (ReplayFast.packedGroup 6 0x45c0978189030a155405c8b94994702c46698d611aa63bb261cc35b187235dc6514d5386b61ec41c88df70f66084c1b580b11b660e7c42e883108064b3c890913b1c12354c38d812f0aca37a416680b30f0d354e1ad839f10ba20c4201885f0f9a218441782131b322d1c4df8d530c4215540c58189015e045c7278f4d0341393e1b58e4e9e9b06d40e082b705da082c6cd80f71ec213547ac4d9984260dac89b86810dfe0adc581824d015e062c2aa8b5d13da188490887650d4e1ca46cc4e0986d608846518b9b226e1c6c15b8cc7998e38241264f43815e062a796c5670aca3912117c787059a193c1174f278e3624ba776cd610501394605d83a09c9f09343bf82cc9c9b0d041264cd38ede1db46694e4ba26e1c4c38c8e498342038e0bd814f084a0e2c1a983070c26085c0718f389c8b0d6c6a9840308f62e1a720c35b080535860588d609c1302bc6dfc5550315358665e87a1197534d634687291a0d02c605887750f121eb266dc73104b102c66df80b119b60c3c7044cdb84f202c465e81a102e60e4c0bd83250ede0dac1ae830f1ac20e5c42e883119b6237c69a8f41059d336e1b583470562336c6e24e3d8a421e4271ac15507d61432718c52f0a7e1222701c12f051e051a058c0b116a6380c418885d1c4f0c8c1cf4e099c120e7a70cc16b07c6068270ac1b31b11384623090809c1b1dec6f0c8cf082936fe3ba87b291cb14b447240b18eea1ecc13c80b09aab4b3c7454b998ee6085c1a94b678aee35520a6c14d22f12ab6034809a816302c43ba87ac954736bc88f40b185021b440588b99051a1fdc6df8aad06ba0e7442e8aa310622d9a551c85b10ba204c4188aa29b7f0a3468387411b7d2e6605881a106d60a346f040b181623832551caa319ae25c45cc4aa392e22a8a5b3c97116cd38366b0835d073a382642e88311c05051e0a388269c0725c45c748c1827e15d43dcc397220e065212cc84f1082074c18b825881630684683872901611c160578f56816335841ae839d10ba237c96a8d6106ba0e7435a80b1185e0d741ce885b109e382419883190da62d4a058c85d11be20c41b58221223610542018e030e0a02c431e87b911821982704c35d073a0dac701c85d10b61da429a82850dd10b96198825305c937fe1c181969bef05f414791209bdb156c1b48dd90311366e0748d9a9bd3070409582cc9bcb06d41634cd781b60e0c66b4dbf884a053c6df4de1871a1dbc0bd8425029e0d4c1f1821500e603ba6eec4031bb3233c88d4dd5907620326e8c0d307c536ce1918db284b31b4c19882589b9b100c6144bbd88062ef26e4c00d23a5371636e824c9b7f0f8c0398f389b771c741654db7a2b219826d9c319164136be896839c9b57158c68748539026214a6d3c3c109092ab61bb8379155901de30780771e71368e1a38339069a35f26cdc0e7004d366668381a094030a4437e49ff93fe28042e04d958ef6364654888e89b130a3c0134d8586d6448489d82910b81165e2b183c1135e13821b3c3670aae19743bd88e7101e165a6bfc0a90146120a677c74119dd1bde3b787c10a92184437b84f90e9935f689d8fdf06a535e602390149ac30ddc6b04d7786ea31ea6b9c075087d35b603987f89ad344b41cf4d65841a09326b0c375175135760b683e29ab30a441a94d5581b6065a6a9c4031931352e2d485a50e99022e045819c9a8f0d4c89d82170b8135162018b469a7f08540774d3b90ba20c420a408ba3a6022c03491d29a6f41c496d90de9a6b0dac15892b49a6301241ee4d298dee170268cc06907c5345e221843900de45aa3eac06d0fa91e665a391e50f31343e1e084809a170ac41a94d078b060e4c0f34d038d4e1702677c73b0b8133ae25f84e099cf085c8d348ed86ba23b41cf4ce386ea1fca66fd11b022e1bfc2734cdb815e105266bc575032d33561bc819698f70e6c42e883108052c0e35291a695231f4c1ce4a8787160d4a533c2170c9928de0238f2693f704fc4f2c575032926be29f8480935b195c8044987878204bc27349718ab643c24adc3c30bd924be1e084e69127224c2ad88cf21e123b642e88df25a9236e1a3824c913309341098280845f06d41174455817a08c2210c42108a90bae20082ea8327101c0c9481d8dba48ba209c5f525b90c2e209830a90370e1472547f7871a42a23f6c56723891aae2bb86aa8917108c24547eb88124aaa3f4c0651e591f1602c92c48f7f00ec7e7428b83560a2a108c1a904211ee60d487be8f6f06a43db4447874e111a3a7c3650b2d15e62bb857888a70e04229441586d21052123c073048d07b601e81ec8e6f17a492b46df8aa6393215cc7572159092e15c824a83bb179c0ee40b5875a02d236cc04f1e991b1e02791ca8bff0e1c40988eb0aee15e40ca8729026a142a2eac54d092a16222cecfbf0455165e2ac92528af30e1c3c8453586d2156c41888df03121cdc88d44538ae6114a27bc359072d11ee2aa90f0880715642014479862e0e7a091c09f0066048a238c7c50f21117e2348588884b053c1c5830288370d7426c44158ab6062a201c0bb03150f8e1c992a685ef11b423d854885d700c42e485f301221f643eb915d23120ef4288922885d30bac19682e885eb066c1c880f08497042c201422d80b23bb20eec04d1f290766036861307c5073e30686a88393))) (q (q (ReplayFast.packedGroup 6 0xdd41bd8c3a8fa31f441cf4dd1829e37428e6c14f07c5472e378874881630e3405851c582421c2c15651c38c0e17028dfc00d01dd36661c58d98a3531bc49018748853b0a74115511f86d2447a27bc37709ed464626084bf053145c62f09170a31b177c0e6425f82e2045212dc25f065e096a6d3c4ab1b4d46167a0853f1fb945e640888e9226145a61b08555024206222d0c55b024216828b0cbbd119e26b24fdc37f13f522be2d2871e8b37156c2cd88ae83d7013c0f5515b9016212c154511f9062237c88f82a5223545662ed871ea2970d746e4cdc9072d44968928bdb063a3062892c313062e2f9a880d10105591e66057855b06d21e6420a4f5d87620eac2704ccf808e011416349bd999e26f461d4ccf8e621ccc6674dd59baa216a750ceff1d4203dc7ae4d038d4a340a88bc60f0d51437e8e4807500d210f2066c017001a0332856c577070e0652854c36d0e3615943c35041807e3b7a81bc38725c5046e0b8811b059904c61e7813122dd40262b184890a7e13a27efc043090907b61fd81ec9f9f16c43174fcd87d211027dfc375072d3e562ef85db05993d461cd90fd08613d362db85af0e993d0e25e8f41878245ba796c57f03cd3bb603491c89d9b17943424e998ee649d2749c4bd0ac60f042704e858b5e1a12738c3810aee15e416e81949ab31dc46ac4e4f8ac64612725c7011151392626285489c8b0d641ce49bf937626fc0134e3d858e17a41654a87851a2a1a706c5670cea1e1a6eac8eb0af108c66ea82309bb30dec1ce42e586fa23ac42782e50dd137362c0819c9b93447488d4dbf88ae07b26d9c563090136662c0815f033935de30887489ac337644b8479990221e626aace931d0a07fc74c46678d42199a6a9c52d09c535162a0853309c5346607e8e7099b7160c89546638c06198a61cc35b1b7d30de269876483c7054c0f143078c0a0c1c3a441878176061a5dec36908052c261638adf95be20444748f4095bf045c54cc369223d26f63978c3691ab0a3418147ed80d63462144c0af05111f2e1b4855b1c191e66474877c8ccb1c7416446638c0a079a30ec369223e204476640eb80d2026c00780ea8a9713242a4442589a6048a09fc575070e114c09f915a840b0e0c10243078b5218ba15ac2b506a50ba60b583068513203c20a408b8116313a117c06d206d08360368f32840b1a4c5b3910320f9050e1c88d6082130e3c89040e3822e2c2206cc35d0ef102c63a181e68117022c1ad879906f60364187832511aa216c42e88eb106202c471e87310f22148420190f1170d02c6058808b0f32036418783250f121ec42b3837b11aa2174418885b11d60db433a87870e36042206cc08b0506022c3cc80b101b2050c1ad837b073a038c42e414386b60db41bd85670cea1e1c38d839d10b62174475883102120dec3b5836d051a0e7442e88311aa60b1c1c486750ace1e1c38c876d03961b6402387ed0a8e0d4c1068d77171d042621290f1171d038e418835b1aa608ba06cc27b01171e643c487b101c602c43cc808b04f219dc192830f06da0dec54c839f10b62174430885f102623ac4278831105e1f341ad8dcd1a8a2ef4229873103a636645b386d30f1e0ba406c82850356042414486950d2e050c4008205059e1bfc3b2861d2546100c4de4205861e0db40da82bf040a1e1c07b85650a95022e058867701c60c941b687990ace44dc15f871b0e3209e4187839f10ba20c442d88eb06f60d6c04580af0a9710940c5408b83421b9c2438539090a37141a0816d01160f6c6e4819c884b14842aa87910e6230d2045c4ab1b8a121c1a085390dc6022a071c79901c61e243d842f38f962172071c2790f3202c43328a99051a19dc08b836d0eda30e4071866302f6053c212838b060e06bc1a98613042e0bcc00e807324220674296878681c70dec1cf885b10ba204c418835b051a0db43b68bbd16ce152c389871901c6100c56f454b86da1e1c2a5818898731e64058866515320a341b6876d1c952c260578184953336cc097811706f60e7c42d885d11d620c41ad8a990e621e442908188953330d42aa81888ccb02c43b68cdb1aaa02c41b68cdb051a0b2c38c87130eda3922331c32306f62c2454c8b4706b630e45b345998cca16643314cdb99b61e643c482790f6138f61ad8dcc9c1344b48c842e585ca1e3a6f2c35b18f5336e66d8db301621e641cf885d106237941ad818b1b9a155489b871b186937966d9839f10ba20c442d88eb06f60d6c3988e3d0315336e0588799050236cc057867711b630bc5e1839f036a21844178cdb01ee2d4c0e9820499b7216c1bd8cdb16a5366642e883110b60dec66d8d448ccf199c8d34d778172216c42e86e9106220e41428d531bca08aa46dc36b11b60b1a353c6a70f81358635386a51b0902c60588cba99a714fc28447998f320c9414680b11ac23bb465d836d19a61ec40d08271871205ec0a7842506a609c41f14cc786b60ddc651cdaf080530e693b8402973715d48854799816235847768ca31976334c14187b10722084c187839f10c21f3c42e883101620d6c5cd81a10806084c1b6817b22420acc15891370f32193c3c3824d0a963d0a5cdc35b04420db41878c39173644dc38d82bf198d328e6b08ca30505115632d8454845f20c4796835b080620e41b68e45170e1c6c05c822e9aa7) (ReplayFast.packedGroup 6 0x384a8facdf9080a37f2042c3fb23ea4b54042536382ee379a8fad36326c20fec2118e0122ea4d44766c5450a660384996848692a71d643a98ddb23ea382a30dc63b0d6e1982042d3611a02186c9b08d0126ba02149b18cf5268214ec1d681ad0a661dcc2a283510bd64684688930d19da0fec2f793611a021dbc76688bb222a189400481df0e62254a042c1ad26c633d42f5930d19da069c9a0860d1a1214ec1d685330ee615141a891a11a2217bc1fd804f26c2340420e8cfd010a3b3468288bd0c7621543758d0d014e1d646784ecda6821834684917508a21b6411093611a0202146828ecd0ff54d8e20b9361083234041fd92d4a6c306b42ef91c28d9f1dcc3b7860d0d9d4d7e0189150a61b1dcc3b883ad261937c63b18df08d9f1b3c3544d778ee21dbc6bb51f58ee21db48fa535d883a33f29adc75d1c154d6603a80eea3eb0afc6644be18ee21dbc3a3874909da0b4c8fa4bd597aa304418a8be0a3eb47d48db51c38ee61dc41d691c2a3af011c11e91d6a6af1dcc2a283510a7614cc7078df9075a46829aac75900054d4e230918aa6a31db43b7934f8dce1eaa9a6c6d11b9d3b363b9876d0d6a1adc682823f1d994d2e9a58cf5081a37e29a5c3ff083233e29a4c40b1bbd37d63ab87631be94d1e20584171bf14d0e3b9876f26854d166e180671c254d0e30686b2a6831dcc3b881ad075617ac2e043b78b9a133c22b83b6a67f16543d4533d8b92171c705533b899a12a4176529b80da4a6a99cc5e7221d06462fa81908a470de42b8852282871dbc0a14ea387123a8a46bc85d1062237c46b911aa66f0c647df43bf8bae0efa99ac34906860c0a999c2a32663134c589532f8892121a996c23d0db135e611e8d78a36f18048db532b807a06fa994d029099e407a551c35d15454c9e6d790f6a1d70dec2b990eb25e94aee4188a989d4f15bc95d8f369d3f3a7c2678ea6a64b157427045318a7e14c427053238af61e32990d30f1fa111c62b78470a33b158c27043bfa33a0efa887c55d221d3bbe92786830ee63bba43ac35d0cb221d4722531f8c0e0fc298ec66b234d1c5e33d87170f0d4c6e1c387daa3e70d5c8f9528b86c206220c3c559030d3c9e0978f2685d7016c17544c186b613020a3c127028d2c0e10d8b02821f0a5c087459d807a4a2a0acc35f0b3901c6038815882530f240948026a62b0d6c98a531985924954163531786ca062a260c36509814c563ee818aa073049481c53138bce0f726ffc0db1bfd4c461468dbaa61f005c00680c8a61b18542e04d3188fe34c2985c3010a0d4c2610081f320d9087610e864ca60f0db43c352bba57623ca238c4710b114c162b78f36a6070cfc19a82c8a60315bc1bd852288d311a41cf44c186d22de2094c4c102514bfe6ac8748950f05ec54352fd8cee42a297dc3b10b7a16cc3a48506a5f315bc2c452f786b6062a97ac35d1bb14bce2f28688a073131481c52f1901e1d3a977c15711a94bb624d84970a32318a975c5dd07b54ba662480bb14c94b9e1b692110f0d4b962b38480851f0a3c1a582910a952c161ad926482530a3c094438387062c1281cc28f20714b8e1bc839ca5c3010c1ec4d4786d6351a96ec4c30e72142a708ce1121294b6e2f183d49a63178c6984abf867e0cd41674a8d957e0c8c18c8a8ca5ab01bc94dc0410135403e1bc91089d4733bc0f34aad80822ab2685c2bb1a153a363b7828d25353556746900f1d4607d41008d54a01f3a3410181f91aa93a8e74381fb201d3a367468ea303e207f46aa4ea3a0ae07cc7514e8da04a405c0fb8e8ca5a706640bc52d18bce1c72965c28f024a0452964c1510a114b16038807311a9362689d8d8906a54aee42c8588a57344741cf4a6b8a32147453552b78b62169438e4665835a06cc33252b580e201a40bc4d9186ba364406c46658b7e16b433247f388360d743f952ad91be225255fca8f06362afa61fc51d0a3230fa369c37d0da528be2898a2ea5570b2c3788dbb9c7a36ea93ec019001a04ca889c74f225a39127e2c37b22261f6a390c6d91f8a1c84242515b8242456c8b451018e1644028d8c2fd04c9122e2ec9146845b08b48d8848a999317a438f4c0da4fa3324606527d8e1249f2892d12516422c541888b2aa37f003c8df52a9801e00340764d29a25634a42a44f979f2e3e940fa8f88a54f1be414c43f386c20fca94fc1b716550fce2aa83f2a5231594270528d82da48aa943c08904154a0e1bd8ca2a50307d475d4b67870a2d9a363c2ef1f8a1c84363825d201149f63838c0aa4ef0a1c88042ad86ae0ab293ac35706b22daa936c35d0ef5468630891a0a4d7083c1af83328efb0d8c3be526391be26b292ec36f06a5495e462853f2477158c244923b090d494e2f38722a4971794341510186c24402068c5e701a135960da8d64a20344048b45241a26e1a043ca873f19ce3f5291fc0a9089d48ee1e084b8a46747ac2724cc98e163322914c5e1091148963a1922aa2c30da48b0410f898e1bf2085c10f021605e2432c8650f25483e2da85bb0d51007e00f80110195482e1ab91fca40f0d6c1ce511f829e159c0bd8581097a48ac3a2854908923f52651c35b19451b7e8b488cf0dbd21961b488ef11ea447c432510182424402172c76b0e620b928fec37b23e70c7c1cd42e78e660b9a8f2c7311e6d473e2c0922a9877)) (q (ReplayFast.packedGroup 6 0x1dcc3b682ea82eb3cbc9ad40738c3205bc0b383df00e6376c10181f919ea36f40208439113901ce30c816f02ce0f7c0ba8cf503f636f403987f912a6383a0bac04100d2056a030c061248905be0b3816f0c921dcc3b681751c0a0bae2f2823f0d1105d60b3816f1bfa1924029876d02ea2cf4598865d08ba2c0411e8d1c82eb103c0b781670c92014c3b987710eda06b42ef8b3305d605d470786050b82254449f8657129905d60b3816f0bbe37f432483df02ea182e22e8a371a390bae3b987710c52250c2e041758e5214ec3b785410a0e05d20b7c1670c920e9402987730ee21db43b781ad02de00ec17585cf0c16177c39a845716622d2c49f893d169a462c2e088690bde180c302862916921ae43288e530e5622a239ac60b0bbe0bac0b7811702ce192402981ad0e6a35143b8876d0e391cd608b87730ee214cc3b6854109d238b44a384d5166e2d844a286570b8218a45af460b85d605bc01d811702ce192402985330eda150430585e909d21cd42f987511c5a13545b08b430cae49223a8d151229a1d4239ace251c76115c26a8b428c170bac2e7816f0076059c32483a500a61dcc3b8876d0ede06b43ce87ff1c4a115c5a5893f127a2d348c58b490ca2170443486b90bde445471b88a92366182c6e38e3f0e6a48da3ffc79d05d6059c32487ff08ae1af45a447ff8be60bac2e7816f0076059c32483a500a61dcc3b8876d0ede06b451b87ff1a461adc23083011c562d2c49f893d169a21a432885c11152182c3958e2e8f3b05bc02986b50f3a1ad417585cf02de00ec0b3864907be014c71284571662462c21e886d008222f40e582210ff61b4471b47ff8b9e17cc31388b322ba45441808d2285d705bc0b3864900a61dcc3b682eb1c52179434186b50daa38943cec5f30f390bae042816f022e35140b383df00a60bac30c843909a22cd2175c16f022e35140b3864907be014c5a082eb09aa2cd44a284390ffe1dcc3b8876d035a020c2f28d270b8218a43414b4188b22d020bacb4d0e5e2d120b7c5330a8205bc42384e102e91d462f986bd24790bae72380831a5d05d60b7804b02ce19241ef805305d605d43a88d231a2a10f45988461016638a268ac8471c5a1db46628e2908c22cda662c5df17c31dcc3b68b5b8daa1a0a59bcb4b0e0e2d0a3a8c16701061d447144947899e2cd23a8c1670c920f7c029876d146e08f42ef843d167a2cc432e8b0082eb0bac0b7817502ce211c71687611bc50c0601b935285d705bc180845708b21d4417547ff8bbe1efe51b8d2a8ea3012c2ef8a37016634aa175c45908ae211c17587511a3634bc3af8d268ea3211c0418deb1c661d7c723440f82ce0f7c21c42eb908e059c1ef80530eda360c15e85e505d6391a180c1670c922d0c0b38649127e014c59883df0ee61dc429d8541035a10e42ef85c10c0a141c2888b4482df059c32483df00a6359c1808b311a8a05bc5a1843b099e3cbc6b8430188ae11646b780831a2905be6b1816707be014c19e876d069606b46a2816f0bd2177c71e8d7105d710e48d2416f82de1d6c6ba416f82de0f7c3b987710a76150417585090602357c20787631ad5103e3028be085d7251c59b85c10c0a10e20b7c7710ede13b42798d570602357c90e82d30ea21d8c3028d6a82cf02140b3935b0a8214cc2708167198a103c1ef805305d61efc5ad8b35087e05d43ae85f31ae2219c43491890ffe05bc6c64b5b899e134468681751ae11efe6f88167998a103c1ef80530a7614cc2a08e01010a138471d84cf166a10fc3df904502ce14246c384f316b541166f38e3b067a0d2c6b582cb054a2c4a662c40f269238041ef8cc5087e014c299876d0a8202142708e3b21c61d84267875517de379c71f82bd208a35aa9a4ccc507be1dc429d876f0a821d743ab80851a1a39540fd88d11ba54d1e2f48847267b0afc6a28724998b3314042c5e90109331620785330a82138499e8e011c761efc3b08de68f7f133c2e983df00a614ec3b6854102ea35ac3df886f19a205bc2848d8709e649c43848cc4a67b014c2f9933d0eba382c9a387ff1b1a05bc6f8c75d1be14d1e029887722ba1efc99fcd7102ea37c2950c23d019d411670091c1208a371a8e0c7710ede184c17c8748a08b411481651a5967a2cd43878b0ea3371cd495151178ee61dbc88b4d838096466a372cdeb04063412207c6e5081d1b5e0fb91c0881f1db43b7933e810b1dc43b688471a8a1c72029c3fb010a014c2079175269519262a285330906020c240440f881e0fec31a8d790a8a14cc32486d909061b5c24446498a8a14cc33c86e5090d103e2078053010a34042068e16881f014c0428423081633e2171d1a519fa103c7094053810a0104029918d03d60b8c9a38e1685c7021402981eb008246341ff93471c01014e04283fb00a647d409bcecd22e9014e0428053026e4db470b4137a6d201ac0428d8300da37041a2834b026e0c3c0fc82d706062c72029c40b00a504de04283fb0a6615049a39349099a3cbc3244053a6d201a4035806d00a602149b68dc71b0e04dc12793630c020b5c0f0882923f205c49508d6a826f0b8c6c38dc71a920d1429d819d0696150471b81770606142409b536da6d201b403483fb069e0d142ef88710dca4dae13b8280a6d301049b3c3fb01354d9620e84051c2d47d68fa841107fe) (q (ReplayFast.packedGroup 6 0x1234324805303f640f48eb8d4c810b00dc03f807326c205bc246844300e64d8401b816f091a19240298b3105d638cc0fd922d1b9501ce0b7848d0c9201cc04282eb1c3502160398df9010a385c2e4816f091a00dc03f843d0746192402987730eda1dbc22b935f18d6267c5988869040607ec6ef8dc10772129470f8e1d0c7617c47254085806e01cc6fc803100fe05bc246864900a61dcc3b881ad0bbe021470d85cf08ae462c43688bd019a08840ad8e1d0c06170421d89a082b71ae43fd40cd80e637e40b780851c36115c01b803100a6173c8c58869222a177c1d187730ee206b412a9015002a170430286090b4638846e08e1f0dae0afc6ef408582de12343248cc4806f00dc039936119f206e41108df90bbe05bc246864900a61dcc3b781ad05d628dc70d8d1f0b9e115c180886d117a021435a86b904b902163b987710ff6387430186cd1382170201bc16f091a01cc0428cf91c2e01040668d1f02b601cc0b38e1b008201a401b8d42819b01040b7848d0c9208f4066815a806f05bc0398df908ae014c3b7803711c203e404f886d0fca2204061840f044238740e5830b8da2450a042c30b010a0eda0b3c16f091a1d42042c3ad02de12343248771035a02143ae87571c8e39543ce81670c223dea1dbc30b02de123432482eb1c650c2e1d6816f00a61dcc3b881ad0616183c32a8e011c6e18342e085e91c760edc4378cd102d605c40bb8d871ad6379c15292708cab19540bb87631bb5195632a81770ec637ba32ac16f08ae1af40d687710ee60eb430685c10bd205bc24686490a661504270865509a21b4464d46558eba4cfa307c30b075a1dcc3b881ad1a023424306860f0b81186e03d902e8bcb110c598430b82de014c31d86b90bca340467a85c50be2115c30d8cd906162384434886d117a220432f840f19ba1954676826725ad195667a83a3034e07e44548cf10e020ee4686440f8d72103a30dca370c1f17a43ae8d0c8c1705ac08a45e58c1617a42f281771be1182e2f28041039608f403981ad0c16254c9ab460b8082072c110853b075a06b429987730a8a0d448d085c502de115c30d88bf1f0223843ab8d328bcb01040b786b90c76014c70085cf08ae17940e58a3704421a2469345e58bd238ec0b78e0108ae173c1d1863b091a192402985330a82138426783b7136a21a42f288a90bf617dc3b08dc71c7e2db46f345e5899e1db43808c9c8b4717bc30186050c1238747108dc10c761bac0d388a882df4d440b744e983f601640c843b98ee21db49a3425da57e38720b7c0731c264d84712816f0eba38b20b7c0731c264d8471283ad0ee615143b883510a7614cc3b681ad0bd2211c8d0933d1c5e1d646f141678ee61db4979407382ce19241dc82eb0c1e01cc0678d2280e7059c324816f00e60ee42f28e250c1638b4175860f1c5217cc1d2805309d2097415e875f1bc513a62e483011f02118471685330eda15046b384e909aa2e0c4da8c9d0caa1c042d1460f844201cc0b383b90bca38942e480531c52183c715863b0d6e08f469184610d1336dc180460f8772059c2f28e2502de1dcc3b784a51b8607ec0fc8cfd02ee378a305c5c900a61dcc3b785e905d628dc7148d2308c20c0443688bd0c1e088430d8e2b094a370c0fd81f90c15183e2f481cb0e6e01046f1820319f9182e67e8f2f1bc517960b386490bbe2f842ef83b900e6059c1ef80530ee61dc40d68e290bca170430286091c5e4d143058d791a45182e2e7830110d2462492145e58772059c71480730bbe192451b8d2308c226ca1dcc7730ede0ee42f286030d9a1aa22f2c3b900e61a2422b84590da2059c324876f0f3a34ac8a18a36894b09a430786b28773059c32483b9094a0bac72144a580e6115c25283df02ce1924029860b0d6a014c3b98771035a177c0ba44a58772059c0398649094a38dc2ef879d1c86115c2e78053146e34b401b830110d221b443991890fca1f7c2f292af1a1117962ef8a371a5a151429d85330a8206e411085e51a9e03e404f80c28bcb177c029921f1b9e019c92188ab1ca5129603983b902ce19243ce8e4308ae0f7c02986190d7a10e463443b982ce01cc32483b9094a17943ce8e330d7632440b3864900e612942f2879d08b24a84695479d8ee61db492544a5894a059c3a8c64905d51a260b3864907be014c30544a58d6a059c32480730772014c3b6876f094a169451b86891c6634ac22c88e110da220425087358b0e1eb2344c07302ce19241ef80530d11129603981670c920f7c02984a50d13115c305c43918c1129603981670c9238cc25285d38bd21d7472344a58ee61dc40d68a370b8234ac22c89b287731dcc3b881ad0bbe0ee42e089b308ae116437187730eda1a0c3df43b98bbe014c3b987710eda182425286830bca372c8de887722ba28dc695803708b20ee48c584cb0ba61c7472345e588ae1ae464844a58bbe014c3b98771035a1ad40ba845708b21b543df407382ce19243b9876d00e638042ef84a516b63812252c0731c02059c6fe87730ede129435a86b9257e381a252c0731c02177c0b38dfd0c92014c3b98771035a182c0bacc9118c226cc31485c080e7059c6fe816f0c92014c0398d4100c221e444082eb1c0a1af44a98e0f081e347451b85e91c161d7c6ed8175238233d40fd8dbc881f117407c84a485d7) (ReplayFast.packedGroup 6 0xec4175401d860200741d683ab061613a42ca816886170eb41d5859523e90bae2c8858d0a91009601283ad07560c2a011c3791b2100761808023002b005400e93668047008c18083ad07560bac185c30b1d561014756430b88220ffc75a42eb80460c04012c41905d5008e1dc847712920c2c00a8025004600744df8301075a0eac48b85d3019602ec0448e5f1cba10043708e6286170ee418584d513d910f621e8a9888ef0c2c1dc89ed06d2009400e80150756008c48b817109aa139c4df86ff1bb9103e19292ee8773147418043b7835206ac199430b8602145c4e94301881e274c2c984770616005401189a9076e032c1dc8301136e24442b480bb095e3484691858f225515a6488916113dd13561d583b122de2b7c2c543b9881e0ee44e9440f8602156c2b4856b09aa11dc1d588a11062237c2078a99082a446c96c8117015e1bfc3279009138d15ae23b856b114220c446f841508c24b622b5c3010ab615a62c4856b0ae215b41d683b10b711356180855b0ad211dc1d588a1081e1352231c88308c5162e2b18f5c88ef0c042d183690ab60ebc1d589d308ee162c20a880d1062204444188a111d2162496c85270c9e118c2b48db30c35162e0578477060226a43ba85ab075e16f41d585e513663f7438e858b138d135626a89b68bcb02ec486447788ee0c042d189d30ab60eb41d88415106222842c4856b0ae215b42dcc92b259227322b4c5890ad6183a23bc90d015e0c042d189d308ee02ec2b444778602156c3ba85b90b56193c36d92d90d061ea447384770ede21642c4856b0ae244ac0bd892a8ad30c042d189d30bca15a42b18519138d186e26c89c68ad30c042d189d30bca14b42ad8775075615a430784d51141183e1d683b10b12144c2b889b9259224922f2c3af075612242f281170c3a2a644db881111d2446c37f8f5c8bcb0eac1d8851909c626da2d1c595075637f46fd84e88b171c1c85e43b789520eda180c9a9091a0eb41d584390dc60c0226bc37b07350ede2af83b68603123426b85a3076e157c2c586df060227b22d1c5a31365174e2dc85b30b5616f448b916113fd168e486916113b1162e48b808b12f113a62c785932255135e26b848d0a32136c18085131372125c48944db8a2627a226bc48d07560eb421d84d7076e14b40b5925089af26cc24b890c89ab20c446f8cdf153112c62c092c8894b116422b87ca887b233c96c440f9062237c54c84d522350ee61d583b10aba0ee456f84e287730eac1d89324876f0ebc1d592170906193c1d1c0af0f950c2e26784d11bd90c061d783ab0762158c2708db309061bfc327879885d70eb41d5841f081a42ba15ec05705790ba62e58626857b00bc959425d897a354c3c64255808644620bac4e3108613920b7c6b90c761a7209bc435019b1774438405388e617841ea84db09ae1b6c3bf8eef0b1612c2023c04716c6187c59c40478c42189464240378c22226a018c03726a200c49a081eb00a6378c15f8e2d0eba1d5402340538eb61d8c023ce2f0c0a389201bc031006e011c02980e1011f1d8c6f5408586d22292023c08500a600c40238435011d011e2468046811f03847194085806e021402980310bd60eac3b9854506a214ec29981ad01c2386c6f5936123424d54719408580a61234018934107be04dc99680e11a0a34ac01b8deb010a390c96686e503ee38cc3048dca810b180c220403780621234766803705d9014e042848d00624d042f580530ee61dc40d68137265a3b3404784350c063364684845d0d7205d2047c07300621b6413c808f091a3b34176813726820d141a580370882033430982e90fa903362468031026e023c2208ecd05da00dc066853b068a1dbc1a5854102d60c0c0b3c5090e950336018808f26821b4430b408f8062123476682ed026e02142f583ab0ee615141a8853b0a6606b48d08429006e37d46804085891a00c49a085eb07561dcc2a283510a7614cc0d6807f00e604dc9968ecd0c520bb422080372342021422e80fd14dd02166938d330eb2346a039c76d0ede1eaa023c137006100de01885eb009e14cc2a0925e806301cc0189361006e01fc0b7848d088648b2018c04700e64d8401b807f02de12343248053035a02147008dc70062173c22b81a700b2462c43488730fbe033404781f71bce0ee471d825d1c6e09542fd816684bb0eb43b987710ede183418585c084ab35246e3834f068a38dc13b82571771059e70085cf0746123403a81671c6e18ec45486eb1c7e1844329416784de4d0a066c07326c200dc0b7848d0c9203ec07e8d4923ae349a042c047006e05bc246864900a61dcc3b786bd0b8a02146de81fb082613a4458824f222a033422e8d1d146e475c2d28d410f8a1acc70340cd80e64d8401b807f02de123432480530bc902160b780470d7a00dc029935f22ba22cc2098085040636e41dc875d1ba502160298037008e05bc35e935f22ba22cc2098457091a19245a4923d0be24d32023c07326c20eb401b816f091a192402987730ee206b404281671c0a38cc01884591a56011c0668e430c1a17042f48e4704aa372c0fd805923ae08f46a681c701f6023c3ec915d205a1d7c6b782bd1bd509560b38073019a186c72140cd82ce01cc9b08e33035a03346e585d3261903360b3816f010a381422c8d2b00e64d8471980370062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc40dd816f1b2d06ee01881ff03f2364a0b3c53b0ede15046bb816683271dc4299876d0a821c7c34585e709c5060e34591eb09c505be0ff81f51b710506688803119d233c41a2834b19da0c140f892b080134a6400441038062040c6cb8db1054a356a081d1a305460a9c6b140358bb200d2038cc8917ee1b7c640405b8c12083201ac6d50d0900260188da50002379c1a2834b001234040fe805b1b8e01c401a81031c7e0c1416c8b1c82071dc41a2876f0696232c30883030e9101c60008de7001200c46d28d0103fa2cca02dc01500623694680802f1bce07f43b987710eda1dbc0d7805b1b0e015c03882bd0fb21f5c8ae919323124d3c4568e251c76040c98685c11c2e17bc8dd4103806236942f385e11c0236fc71940719a024d4420f8e2480b7379c02d88cb0eb638fa02dc0311b4a34040178de703fa1db470b805b006a02443ec915d232622b471d80711c02175c94781bd09960a6c345407180621dc419e876d069649542f382c70e3d00d63b6876f269e0b8a004c0311b4a00046f3833d06964d44712817102d60b1c6b582a10012349c038922d030600d2038cd870a7615049b28e170a1213cc5f840359b0e379c1a2876d0ede0d2c1818dc705ae2f7c5ee8bd306f61d846c840099bce00c46d282a11b0e0d143b6876f069602bc82083031b8e0b5c5ef8bdd17a6105489692f480034d44018876f0bca00042e585c50b8e20746d44001800205bc30783a50bca0644038800900b20b4c0188141006a22c445b91892426064c0818db483270164018876f1aee1d2c27691b70206367201ac5f50eda1dbc01a8626828305bc1d285e500020644038876f0e622cfa004c2d3032200c43b6876f1b26370c6e781a50b9600bc35d81410be20ba4004805b116622d46e09193110235dc2598dd704421cb4951863b1b961b7434387af08a2161c2504191806207ec1008d9280e300042f283a502de183c018876d0ede01c46d68dcf0bea01640ef91150f5622c435a82e880e300042f283a500621db43b785f1032201640ef8071222a020445886bb08261eac36e8da88323179400083a502de370c0a0805702da35ea0a0c0311b2600bc2f886bb242a0ba2038c5f103be4454458876d0ede0ba401ac6b50f55000600a81770bca0e940b7860f061e00c43b38cfd19da342467481a70bea1aec2e581f505d2064c45988b119f245748c991151186186c66e8075006a02bc05181910012000403181bd096633941af8221119634440a081db04a606ec12791d904fe057c36e83f71a0a16d46df8071009233d20ddc7670ede308c608878b0d2a0e64951885b0dda1ba20a0c35f0012069c0ea82df050e05048cd869a828318fc31d8140832300c467481f50bea0ba44599193006a01d445891150b9606440ef824f05a635dc8ec8d11244206646724035806233a43b985450a661db466c8035037612cc68282210dba0ec4342461b84ae017c0c845e5a532179494c8e2502de00c46d28dc703e60e943b6876f16462cf459f8a2725ea03f469d43a5a5320e92307c76d0ede1b443d545c78062172c2e38db0874b0e94712841f0bcb05dc68043a582ee091e211935c82df05bc368911682df05bc35a807282df4a642f2830f02de389430d8d010c1e091c3248d4882df4a642f2830f006205bc0408b330402186c67e416fa53248b42f2830f00621dbc30d8629074a17cc307824718f2268c63a8b330dba18c43298ce91a0a33742e5863b00c221dc43c92a3104605bc127872b1f923442329c031040234e4324c0fb14d118c60188dad04023422314c0310a8a14ec299854119f249e41008b328c374104307c031069e151419e85330eda1dbc63c8c7718ea30f436e8dc516fe0dec2438b7d07323184956885c8bcb48b40bb82e385c6389468084091c2d174e65b8bc10d2632ca2decb0b06322c322dcc37906b615442c8cdaf0315136e7ec910716cd120e1a38339058d0ec634385e309050eb65478a8b152a0c7c88043ab822e43da00ec3252371005600a801d03410bae1bd8e44803b164426d8587076205ec4ca835b003a144c1d6876d0aca0bac1d5912b0e36045c2c0897521ee203c43191fd13f90eb61d689f889b7067c4e983ad09b516ce1bd92068b570c947a74517861e135a1d8c517076215943d944d786b6135a1dfc56f077d136e28c84da885723ac21545a39dee07d478a4591802a274a2c6c379240d162e1ae89ac8a471544291456ba4c62172291c35b0a45145e3d085168ad30c641cf43b182f60ec228bc01d13bd0f9e01883e687631dbc66d43ad875a0ec425844e9a23a499226ac35d11b10eae1d583b10aca138a25cc619087d12be18b8fbe877f125c2c44015932a00543d283be88ef21844178208877f00543d383ad076200741ad8a0912a20dec191839b1f8a216c4fc857b0a1217fc97d815f126100562d980150b5618ba00ac3ab075a00542ca8438802b00544d44169a282106a012c57b0a11005600a83ab075a05a418583fb0b6616ac31883ab075a05a401286e1061710342118419216105a601281690dc20eb41d5830b07730ffc2058eae875f00f41df42eb87560ec4948416987f6009425c83ab075a4d2c01282eb07fe1034679816886173aac180c4171d6d0bae01283ab075a4d2c1758cf702d10bae01283ab075a4d2c9608169875e) (ReplayFast.packedGroup 6 0xc3439484cb0a2e17f442d897d11d64c12265c51312e50fde33284cb043e25dc4bd83f70ec2109610f89770cca132c4bd83f70f1615c41bc855111ee0d6c0d18869262a4c9c36d810500ba10921fbc8f706b6068c6f687f911ba23a440987d30a264cdc4b989670a2e24841bc8571032e43d402e810507ed145e0d781b30bfa0e2c0af897d0a2e0c0a332c21f0cca25dc28c896e8ccb087c376866514051bb63a88519063e0d6c4f887ff1b9224b41bd837513e6260c28985fd13cd199636f89ea8b830d6c1ba8fbf0b823722307c6ff0fad087e30785b50b7e1994187821f064a1bb43d486490dfe1f64394874906b60e6c6e4885f129e1f343b286210f4a28123ecc57b25191ea63078665043e0c94376830f06b616b42df871d0f5227c42ad839b10ba20c446f8189022e1c944ac90f9110d1ea62d685bf0e3a183c332821f064a1bb4187835b0aaa0e6c42e88310312045c39287a912be43e448d47a98c1e199410f830f064a1fcc376c19f0fe9087e18785ad0b7e1c7c421875106b6087c4f88dc906f21ea210fc35b0dda25ec8b4910110620cb410f46ed86b6372436f83790dd91996332860f0366067c4ed87d90e021fdc3fa481d863e0c644b347d98ab616b42df871f06b60e746c8885d0ea220c43ec4665835e183c332833525de067c3fa81ad13b6156c1ad839d0b82364232cc55521f1183e4ed860f0f4a220440e88a3114a0de44768659033e247a452c55b10ea255a451c81d1102156c4ae853b12312076440855b06b606c40d6881d1b924c540428709015e193c126836b12d52076440855b06b60de40cf87f5073e217446f847d103a1de2440c30f06460c7c4408935126e1d7e1b5875e9103252c44988fa8e8f341c13783e28e4b06cc0d6925a8b831bfc42e85c10599088e42d885d0dd220c411193168c1f228c392837b0b7e16d43a381af0366183c187831f06120c1409a83350716199449089730fb6440c8564665836606b4332460f8e4a0dec440860f13ed2206392837b06b606b42ad88811b920bcc37f8709022e22944b9488186f6183a40ec6ff035a067c496878b025e2292392c5bf0b6a1d1c5038725035e06cc0d6830f063e0c1440e897c8e4b156c0d881ad115a2584392883111be105496c8889015e193c440897c8e4b0d6c42e92650e4922b62ad853b1239229619282cc91470d6c0d981ad1146281c4c5889d06ea15a46e4885d0dfe1c24418897d1532045c167836b12c225c448e48a386f6228c26b885b11d61f6c4e448a3863226244c2872f21d5227618c898a910f246c23e890e91030dac126487983ea33b2438c31110df0d74671877890d315c43dc484382e6443a411c1af036606b419288d5103b0cd433247ff8a9e13a61ae831f09d222223fcc54f01b11efe0bd87be8bfb0e2c0d781b302be17f23fac37906ea248a3f2c9f512e627dc2a7870901b11f6654c87d7822e443a3eac0b903091f162a78d908f7f1dbc1c9913a8f53067c496479d8a4214ea3cccdd509ad1e2e38489208ecf12ac6874665858e04bc332475f836606b458482c88eb310cc27347518ea225ec38589f08ea31c24383896e8e6f06bc0d8801b0042483c0768277071225fa396c311073d1cae95d885c8e4b067c499470186f20dec49945a1850e1682253c4a718411bb60cf89208dcb12b424246dba01e0e7a36bc33506051b3618892768d3b1a8c0f346898e3640ea338c60723c5040608087f50b11197e1dc8eaa8cab018425986030871194e00b800d01951926097910e8c7f0a3419282ca8c770de44298dfe8c630de41ad90fe8437086c98e46298bb62e7230dc73f0e720182307c7db0bcb43f426b45cb8ae237fa2e3c35d1b290bce1ad82f309ad170608b92ba849320c446f8a99224e1de211cc23904920d4a2cec6050df201822a2c099012e009a203c4070942221c922453b9ad243c2299c075230d12ce320860d00c110863798f5b0e49104e1ae92e287ef23744738813101e065c091ca99024610521d8c57b22f50e960248d3107ba0e662f38786802b00547514129802a04a21a8c0151a8d0ba600a92e685c7005470a42df802a362216cc01524810af600a911e829b00540a64253802a340a123c0151b35050e00a814283bf00546c241db802a35f20eac0151b4506f600a8cee837700547bd416f802a45ca0b3c0152209050600a867082070054908408f802a471a039c0151fa9018600a85c0804f0054013405fa30616bc227405380de448a022c04523dd002602183d68003014c004800100be1dc429d876f0a8223446fa405fa45a014e004800100620d3c1a8833d069605bc0b3805f048e01cc0478061084633a4686841719ea179c92a805311460b1c6708d0519b20934150822915f5023e2118cf080e7108c676406180620d2c19e86ff059205bc1a2842319d20a8c205814119f2232c1818ce505ae2c2a02fc009000200c40b3816f00c201cc35a86dd0dce1b4404785c50ec6365c6788db91bc637bc6f8805f00b2104c21092551a7a22cc68d8ddb22ba464c022859c80c3002400080310ede05bc59f876d167a0cf41a28533069615041638b0f02061bfc0c1830516320e0459183112295017e2fa82e91162462488a85cb00be186c0ef8def05b20b5c0308e531b16232c70e4167800200241a2834b02d637d4181816682df)) (q (ReplayFast.packedGroup 6 0x4cda1d3c3c523fd008e48485131396242c1d38023075214c425e89090a3a264c4c0835b266e0c641ba885d1bca20c44d890f7022e3d044d343a98752242248fc611123d248e19381789243179c1ea43a7874e278a011c02303410ea628c89c4874f264c48483a9074e489c42e85b2923f45ac1fc891d80ea0f8a460c35b1181246e1c6873b03cd24661bc9314922f130c5004915850e0c548804913897a160c285491189ea42da487c217042a0b02486c3e30cca01d405481df01dd242601189d0920f1a743d948ff86ba4cda3ebc3931fc11d7e02188e28047008c4c9472585c2410a295c44900c1008e2958023134d183e46f88311532183c88d40238fae146c28a89c513961c944ee855b00451c962c787a30ebe278a011c0230dfe1c2439248fd8af648aa271c16f004e0f3c271471b8e3644da47cc049223123de000854891770fc48c385a5001a0f6244dc3d909b9211630882d0904744c418f92b88fef0f24162453182be1d0c8e743a3851a0c943fb428987820a2437f85970a62193c1d18fdc8a5714ac3ebc19f12511efe18c87f28a5714ac3d189e31326163c3afc577070e1dac1d483a70b1a216c40988eb108a06542bc87db0aaa04d439489cb24562712295c9dd132614ac2bb89e30aea14844c983790f4a272c4eb890b22c2364439589b10dfe3a4c4e2472b86ba36441ce84d30e551cde3a1850c8e4b19244b646c3889605ba295c37906ba1da41d483a70ab62a4429546658b021e32330cbc501b62baa029c61100a5195610f8014833b077c0ce43bf877e18f68ab87508513158c6f6911b022e239c1448ef48c3719ac03045f78ac21e1a2e0d30311a90efe2a683be8b7f13d42788fe68b77012c8c645b5842609da2d6c33f2279006e32b801a8a8b3f9c2788fec8027004c2a244b3802612ca265c0130c3510ae0098654806f004c01b401580260052174c013238504a6009812885b3004c17442bd802634a2129c01305b1091e00982bc829b004c0a6421f8026094a0efc013048d06f600981bc8377004c0dd416f802605ba0b3c01302cd050600981408207004c08141b38026226a039c01300e501860098060804f004c01341b180c649a20d7c04f014d06b609781a38ece14fc7a04159836e056204ac4d300720252010ce8f004241d40f98ec2804308040fa8e9a8037155c2e340139212264400984cb0346077c13c855b13c20dec3eb40139322068c0ef827912ae10ac26581a303be09e43d292cf036616d43b785ad0b7e0e440ed81b1035e1a8c13b8021003603b42dd854f03320dc4411801301921b9c0d683671282087c48388fd06460dd42e087f302e6243c8c288f6843f087c87c45bb922a022c1b844cb8856276a1fbc5870f65087e1ba897e83bf10ac3d981df08561eaa0efc1a3085616ec2da85ad035e06b43b7839107ee18bc10f8999133624ec26581df0ebe05dc1fe44cb8856087c4cd88ff22c2263c49d86210b2a16b40d785bf036606b438f84cb0dbe1c244cb8e391bda34dc11b8117093a46144c643f78856087c4aa899911fe224c4cd41a3850226440d189110856087c0d087bf06d6276c10f890d139d068e4f089910856276c215821f25ea218c42c885d11be20c442d88eb06ba10ac488873712121dac35a82210ab6328c54c911b25b2045c37f85cd0e4a0fdc3328703053e1ba431e86611176068c49789a5139e126c97c41a3834626ec47c93050d8617dc4544911932224244b189110aa243ec4ab49118856087c4e7490d8a9e258c4b5837712071c246c848fb86d63a3222dc45b2635232640988eb215a23242bc442b8856242247bc51d120523d636c804b09cd23b6275930a91c3159c3c348d983820b8a1f3c06d008217a41f348d1820a01743da458580ba027c2c248cb8efe072245ac29321ad22ce2f58d82812b041404a48658a7214dc7ee80e381c63d02361c37b0ade21921bec57f0d8509661be82588ecf158c3b34239806208e2458c03124b104260bd8108877310341dc46c382ae48920ecc03103b116760d9859c89171b0c245469d87221a7226ec55d09b91c5e2b38716915b175c99548a58bb647b20eac34103a9228e3378ce6913b00c467448878062369215ec76d057909c63b78270851f0d2414748818062342a0eac34f03a921a614a86fc87070de41c14843852605248f3481d8eda49723ffc0bb0f951fe61c883528d631ac486247e586b60de42b88523073a03e488447d98aa211e61ad9300885710ac3b687d906de11e4967913a8f170d6c99344798f160e3c1b9838b05021f943ff87d906de06c40d68677049a02bc40e84790ff120764ce889d0aa24c5223cc8f50fa626444a0847912fd1ffe3ec836f0f7e1e2a3fccf8b12fd1fd60b984e28fb31f6414147e58856273a3ecc42b139e1e844c889e106f615443ebd0f912ad1ea62aa8121063e0bca3c5c42b03411d461b084028e6f0dec1bb89648e0312647288e40885726443d389d50f46067c3d38701124e278410285770b1a258c42d842b0e6d1bb61bc8ca288d30c6423485d48bfb153c2e3451786b615640c444cb87ee25a2212c31707350fde10f89770cca0d6c2d685bf0e3e0fdc40e8967084a0dd42b4885b10ba4c9c47588df022e3e2c289897d0fca160c19385b502a205e427380530f190fde10f8977035e06cc1fb838b029e) (ReplayFast.packedGroup 6 0x14221fbc3f70fae0dbc0a8858102f6251c39c873f0e860b4444985090a5e13143c392a70e4617a43fc91d324fa0c9c95a49038a3a296a038c51d00e20dec481851917dd240e2a88519120631fa23cc55125da147423c89568d972f541ad8ba30736217441888df12c21b2c06c4963948a298436f8a6292c331ac3a88bf492bb2574542495f9492254c50c495d949a1b7c544495982fa39224abcc41176e331c636495591261e1a41fc83f018a009a24aca7d092a29ba3fcc76f04261fe24a9c37923e525463f98a1a88ab0c644374317862e11545104317863a0c5c521494f8da2341a4a6c0db177d252e78c8ec101ee3dca4a3c9470a19252610f8280928f341c07983e292273aec75f86b71d79024e1c9857f033202a44a38913089e02c40498b98928f191c91f46c58a322b920b0c16102ba009a339cc5b17d21c1c5f246698cd219cc26586c51a0d1a86350864c928b146453b49418a32295249fd20b148d24f621481789277146454249378a5e41ca49ac28d061924ce0a58232926319fc3378060907f20fc013492da1fa4c121a8c28d0e8a0d42495c49f092e324215ac031056924a624b8c94833b0e3c0ce492783d6480427048d18eda160425e91cf0cca1c442a486110e9201cc6cc844d26b1229e02f8548910b4934451483f811e49ea3d7cdc50f5d1fc614983028dfb130c37e47d98a32327a00ec1570039148e0aa85228f171464625476785262072361c5191915174e24b8c428a47052c01344558622288a14ec075004d03fe0d680ff0f4e313422a81ad053a148c141893b226e0d6c65b839d10b62174573881311d624f441890ad206e15e434685d3026a034c3948731043630b489f81e5020601cc6009169194d1a5e25483c1087517f6196910088ab313407f8a7908aa148e0d687a301fd11566468ca3033e24ea14ec19f01ff32c407f8c4d14f20a7422a41a39b4e1d9c0d1930f0d850a761bd85510bf903fe07f81ad0a46313453c82790aa20a743d086970cea11e424d8c710f16045c28c81a3194d1c061ad85908b97228c0304523989a115453c89270fb1115607f81ad053b1e8465b40ff81fe32c2107c83906ae0ddc107829d24d503fe3d88cb3035a29e462685230b722b9c2a880ff0a3a14645c68c71194e14ec793831f180103fe2a8835b093e24fc97b880d10621fc442e80ff073a034c1ba83e3029e2dc422a8c268a47313429181a106b6084c0d6836f14f20e443b6817b06a6172c34091370e0220c442e839f073a0dd4616831f150e3002380c6f50aa2084c97b90f7015e045c12685e9056e07ac391883f2031172e6468ca30e020dd406991cd1859148e53c8ed11966313453c8523171a154487d8bc08a47313453c81ad110a148c2e58c8c910b1a045e0855106b60ddc3c5839d022e217441892f7015e147428c8c71194e0f0441fce311e81172e65187011ba2172a291c9370a46328c56e45d5a3f2002a233c37b0aa243e222ac359093e153405e865b114e17542938467110a1f4c41f8454914f0d6445088a710721f4c22ac455065e3912449c67d0cda0182156c6ff022e0ab2444cdd50ad11fee62e8731182d1f9631885788f8b45e420a46eb86c2062a0d6c1ad1969058e0358162835b06b453c87c50fca31342ad86eb033e24ec87c8b8d04261fec13c8cb28dd7156c0cf893b0dd6328c6c890f91942251456e86ff170a04bc2bb836b075218fc61347e594f21e94659819f189a22244498b8d0426208c3fd83790fca2ae4192828d06d614d442e8e27152d1fee411855b06ba36442e3839d0dfe1c1c327885d10c220c44178415015e3004653898706d631c412687fb16a206d4191928691131e94498837911a1215635f8d350ec91fee638862316a11f160d68a79050231343d2892d10b6204c0cf8941126a2b9a375c55b194636443838c9682b30c840ac41ad835a32c22a7c36b0c7d06b6626854f035a29e43d9827916a20c8c29d8b8c835b06b4658469786f624a22e5c377125506b66268a7906ba1f140d68937073a216c4098ae70b962f020d6ca79035a24cc2a785fda1f22e320d6ca79035a0dcc1bd837706ea2f3c5d38947029e0f8c3b7836b064a2a1c9628d3e835b153c1ae839d10ba237c444835d073a217465188df0bfa193c646841b194e06b428e8c708d2b1bac34b869510aa1fea4a3c823173d25164118bfa8f8b31343e2893386ee2f023e2ca7912660d743e285fd264e0e7437f864f022e21744188415015e134c92b8ca6926724cc6638c8c9287153c2c49155112925068138ae6924b249457a493f817602e45c245978952165a49ec8eb196e41f4573493b86f60de457a48d186ba0e7442e88df196626b464647e586f21f9242ac8bd10a9008e01188d08b0b008c2c241238046048a3dec0230f79002e011800a8f6b008c3da485580462152454c02311511f0e01187c28f77008c3dd493786f20ddc5554935a06e32da499cbcd22c22eea498caf322c22b723bec5530e1e1df2497c4390c22345a496cfd925ea2f3a495c375174d24a61bb8bce8da70a1c3694927892e3232444c88918011f961ba8ac48b731f942dc49258e622b12294c5290dd23594155481b86f643fc40d490b90ba104a06ec05d01ba242641888df00460da42ad8a99031626b4082803324350bbe0e382ef11e90ea61ae843121fa))) (q (q (ReplayFast.packedGroup 6 0xdac0a890390b0206740e0826f0b0e341c3d7419b87ee0a0433c81c30b0e01c412c81a102a2160496780d908c629ac255819b0a1214bc29f85410986120410b83c306a1066e81c836b0c224b5c1f5845f033646fc207808f25fd0d461c5835088c70fdc140858700e209640d080d914d6054449b82330cf212ac71a848708c6117e81c836b1fc220fc1a09128842f1ca422f83191281070e2c3807107ee09640d080d90fae0a0410b866908d229ac0e184ca842f085c33341c389560dac0e183c30c56474c3f68442892b146451644698cd205444a38937046638d4255848708c7031407743f78b0e06840a88071207216041fb84bd025e48ac284861108c60e3c0ce8fe1001e00341688013025205e42738d4505660422231c58707ee01c4234846325fa1eb2231c3f708d2161c0d081510b0248ac39480d90aa2125423144698b0e068403882c50501118e7538a8088bf24ec2f2930487ef03644a243bf8c22181422040938f2a024a156c4bd0a0e01e491542598ac612f415681a081b3161c0d0825904f2036412c807125fa161c3d682c5897a2da40a886650c2240e41b587d70cd21ce48df807523a6023c48681c30d42018212cc0d904b2161c0d080710ac612f4156c17b0b02221425e812f02a22da48b788c5006e199212cc58701b2068425e80710b0e05ec2c091d50f6642a42b287b10cda152491f87d681b3161c06c81a082cf0dec1ba8ac881b3059c13c81670d6a0d6c038822104b20ab406c839d0eda05ec42d885d11d620c472086c3226e1c643898519058a0e2c0af83510b550b166578f8b18550366156835b073a0ab416284510aa20362156c37b06ee2f2206cc51901b109661ad80710fae0e8c06982ad073a216c28c8841177e30ac5a781d304b234d412d43ab9062237c7208c8b0836324a06cc85d11be216c47589c3195a32bc5df80d924da15bc3c993050b9a1a52162c35b073a0d6c42e88311c82322c46b8c9282cf161c3d8858705020d6c03887d702ce24ac06986c31ca2100a156c37506ee2e92129c2bf1131059e1c7821302f60dac3b787d70ff237dc07480e703be2364063824d0d021eca049c8a3099501c60498a5f0b0e06840498c65148e059c25e8551055a29fc0388b690e52094c540892d127d094e25e8b690a62094c3d08a5314de11a453e4071812615440b384bd00e2291c63282ad14fe1db40bd85810aca15241b783570ade2a043eb85310152294c2588b6906ea15a4143861107d61ce498a885b10ba05bc44980af109214a427242ad86ae1c244388dc916d2294c1bd87431501059e0498a77148e45a4418885d18ca17f48f9409380e20ab41d583f701262b342b88551058a20c445085890ba6127c24d8c5102ce314a162c7512516310c08b8f4281270fdc1d582ad00e2117c62980930ba6127c0b38c5081270ab403883ab07ee117c62985510b0e024c62a87b1077e059c6214093897a2da40bd876d0b0215942a4844506de1f5c1298c4301261d4405d82c5101a0ecc231445fa262126c473896118850fde156878a87572f8c156c0710756127c24b82ad0b722bac56d8ab510462bb40b386c4855b01c41d5867708be0c7c41183f7101620c4425885d0e5a482c8f9832d0d963a4c1568f428d97125c612853112510fde25e817b092e43dc08b8f431256324c2b2815104f20fdc272445f892e127c18f882308be20c442e91f3065a0ddc8808bbf04f232aa22fc5510b0e4bdc8b480af1956322c65681510f42117a33bc0710756127c24b855117f2301433c867710ba14644188bff25ee02bc6d346778756127c602835b266e2f5c3658dd918110eae2c383ab0341117e3408567226e1ec490180070956121c24281b304650eae0bd80710b0e23441d587470cee1d1c2a8845f198644c424d88e712c232523a3c55108be1464657445f8ade117c90543ab8b0205ec038876f0fae0eac3a384bd0a6215942a480a902a212c41f5816f058a10a4491474787560dbc468858100e221640af874301621e84285850d126e130c1f488930f0e001c3a386ac90b3216428c8c2a90b30c7c1b7835b0aa20dd448a82870ad2379498a885b10ba218c64580af1092216434091370b1214a637f85288757161c468855100e2255c298831f12ca30cc1ba85691bca2174649883107563d0a4b2d1310e12126c4738871184a2586407875092af16044ab80b10da21eca4abc957195a245461949578dbe1c244388c2a91a30d6c2a888d126023022468c07111a2301c4ab84bd0a622f5c1ba831916d237941298bf892af14645ff48d18aa214645ff849b0a622fe45eb80bb06ea0c6498a467786de15940a887b10cee09e44688786929f1d0c184449b9d262b7c7a1407180e2147453440718b0e01c40d0447981b62eaa1fbc7a111a101c603884bd07ee161c23c88450fae1eb223cc17b0cee15941b787870f42054413c88d080e301c424d851918dd01c661f83f704f20fdc37383f700e21e840a8836f0cee253c6cc8845237e14bc29f878722324b9423c494f88f244dc2b391a904664b9447c84868d971d0c4a74071987e0fdc373851d07ee09e41ad81510aa20fdc03886690fae255c069884517aa1b2c5d1852f0a7e0e6c2438861015e44ba4abc743128d0fde2c383f7097a21143eb87b087ef161c1fb87b0908b05442c08b69108a) (ReplayFast.packedGroup 6 0xdfc1cf885d0756117a15dc08110b2168c11481bf1032230c34d85f10bf641b2158c2bb06fe0ac41cf42bb892a154415887ef0ad10ac642e88df126907161c7817b05760ac40e281da88ab2c6459e845516451f46146814f064a078c1f192d301ce04923c5c583120d1cd641888df0ef224a2238c94302a2255c1c0445f92d225bc4b04381a072117a1b6c12b02f2098c55682cc8207040c39a42b39c0604c422f4263813205e2081c76d06da098c146814f064a078c54391e704320794092810284c7250c141838b056615443e882630e4e0dfc1bd8945092e43e45c04263861e0e2c2a8838f1fc2098c3c5894112760e0439884708f17034c1b6878b0dba1e1a3e8c2b3071e3f8407480e7024a40e41c5815102f2004c3e8448f891e25aa3e8ca6b12d624fc9418c3e8ad32bfc2b48afc8f170e2c2a88151126e1ca43c58ea70fa21e0c3ec426386da1db41c7817b04c50ace1c78fe105060db43b6817b1c1a25dc131c2b304c60d4a4bbc2830cea0e3c7f080e901ce049481c845f02a225dc0bc803f1fbd25de37382828cbf13ac10683b98c261432185d27304990c0632f830b07720c0242bc52f10ad25d6309827692e70d942a8818882070e3c0bd8e9902060b2a2d5c5ab0a1125c603c891e826312f4098496f86ce1464541496d82460652349caef0d262baa4b5c5190a3a318a4b4c51914e101c60388a6306ce28d24b3c0db14fd259628c8b9692c3146451d40dd8e0a03723c5c38b0f15255e0958178921720c4485412380ba048c0c448af864a055c3a283090c2a143212dc5b1115d075e0eb825a85331bec14c49478dce1b8c23c491f923e4a14683493596ae11f45a747fb8e5e1fea0afc73314b1041e1c98d9901621d0c0af81071269085610a927a9287144c07f493f8a3a1464640492d8ade2e4a495c27b0c83144c3204929a35a2e42271c56309c5248e1bc8584906b07ec79e40dd86f23f6442d885d1026065c06e81948e0b0de441a46338c9e1c12295c4851eae0f34295420384063a4482581fb20350cde19b863290d30dc41a94203840607d41008e9c840741e40f98ec683ef248c0fb81f904063a6a0fbd07503ee3b0a06cc92901b221a2494c411083a107c7574923a13a3a940fd905890eb3aec2058eb4904f01341ec47f582e648cc3fa46658e96472c3088664800f02c41d1837d2406001c35646d7866e1b5a149c293024e209a335cb15050e2c82292c31b10e9083e3fb8072802b160c335867b037a005410f877f0ba106164189317030a149410747dd8ba2087a0dec66b0cf606f2139c35304e60c323a4c02702de1d22380c35b11b1135e2ac8700817f0d6c1bd876b09ae21741db80be8cef19dc31a458586b61f7205fc57706b615641bd84d7262a1d1c179885b017e04144098585032d245e1b091c480ef0e348ca8f4f00ee079a43ac621186d0496092812b004d20d62ad887488b7132c48b42c39c1245a20d5c319058506a60d481ab0dd10d8e384836308b512ee25d883509b124360e0802682d30dec0b487da91b30c8c7e248d78aba1392212c377084909261b4824891a30c8c3f947dda2d20c743ee48c1837a079a45ac595212522263988888912b0dbc33e85db0f0d21a685c84191d75218e2bb881a8ecf084c1c487668cbf0c2c32f485981023afc10090dc8fef110c303843a8a4f42b429390368247041409147b98e120c7c8a547af826a23f2241c2350905196e10c87ae85530cc415443598e662b22197c37506f22b02118c65b06b2444c19782308f5f0e248da474f818228322a6c959004d08c63a780c10461123e247849714d109d62a682748c97192c22741ef83de141a3c9c74f14711e0e05d80c11479192e32583528e9315943fb437f8ba6297a161c37f11810ad616182b482cf0de40b3464180e203fa111c365044510862f3842088571904215474786f21ee239bc37706f60de4558472792522a02293c1050b0909d64a188950cba149c13a471987920142365ca6f0cba28e210ec44d04391b161b087268d87148c03a85088d4340e4009469594ee294c48a8a468d13010c1ee42a5854a134c5ec467982d605c486b883e8b5716ac28643af88c20eba33bc5fd0c5d035e06b80d50f850b063c1866d058119a63858af08ccf055c39b4637a40618ba2fec3e90c0a1432058c57f01611796220843b0bba467a2dcc5a90c6d16ae26187488ae30854056406b80d601bc3c645398e7a0182294c4c30a5107be0f785088a63125c5fc407d87d601f2296d22d07760c220aec15d116914a639e8868899f036c5e344b18962133c26881711f6d12c685e817109a63eba24fc49f096214a40f88e95099e3a72294ce91099e3a22258c1fd03ee406c2679010893f4ca424f81f31d3d127e82d84cf20a1126e021931288f30204234c46903fe07c48364469a12607d482a44638a5a14e424442c58b4a3d2a06cc423082e3ab2038c2c504f20364038858707161eca22fc58102a20672162c07101b20a0497e85870f5a01c406c82810b0e0b140d040d981b21e2a1fbc0f1107d0e2e2b2868886a311e456642598872010c22042178a5e26ba0e1c12f1e85066e22688cc81b3161c0d0819b071e01c47f0821306d6054481c8581033a07041fb80c704ce103c9678d59049a24c4340825901b2070c39f821683870e3c7f0821300e2)) (q (ReplayFast.packedGroup 6 0x16767e1902080d301a46b945898b2a110a2c3c68b0df9075e284903f0a1505863a18160823b1cfc35341198ee21dcc03040df8f2629ba050c04516a502162ad835d0ed22c1498a914b010a216c42e87030e1a194432b8841035220c454c8119023a0a7c37480a101861f843da87b71152037c34881d68b0301145c7456f808a32e22b6c6df0ad301146544553808a323a2a8c045178514c63f983ca8a3b011460143cb86f2156c1ad8b0507961d1a28cc3c11b561dfc27045138f2a087426544e589ca2adc3838aba89cb1c2433442b989ca0ae4850875b21d9139637f875505721d8485144e3808a2f9c3858c5889ab01145bb929f17cd133e02292748983011463944bb89762d843848b1289771c1c3858b168957011453d44a58aa6135224bc70b0e1232b2247c045197511e60228c4e88cf15d43b485530975118607d8e8688bf0114574408b808a022a22dc045185d02461fd809082bf1cbc0af43ef808a26f21e9c5750c750ee60228cbc841b1db4123810683c70fbc286416182c2142a083c36b064a041c106828d1006078c486438f94360e3c557437f899e0dfa1d5c44909950e861bc83aa808b19040224393978e0e3e06d8aec86ff259c520430d87421baa17ec3571f7d0bc6397873318390b260a489aa85832fe44918c8a8563322c2528cac85530d5c791407180e2138a106c32504190a663c487fa85270d848ad42718b52116a123c17d0ecd08564958ba083bf044c14c41db818a08520e2c76d058106762a9872a81af204c1c3903701ae1ba20ccc69315510536154822a820732bc3878c088203436c85c84611e2901160228f5281df0524149407182fe01c2074c37b15dd039e1c6830c80a304cc0be9296808b24ac07780450b06117c081819d0d8a154412380e701d205bc028837f128605441be84bd0a12211415892d30852139c37f814d092e14c418f8100829b29fc18b92b90ef1040629d8b8080a301142c1824701d2117c073816f033a154408186c500a205441be84bd0a1221140a6817707ea10a4216825d0f8e11e4273808116ae1bfc3bc810111ce23a42de880f0fa60a840e2414d80a2091c22f804506fa03a4073816f02060c9c96941018aa2040c3628101029a0e7c39a885c829b314c6b08b7482030b245298a7f10e2291a028c0450506160c34e824701d2117c073816f033a040c028810102ee0264009814d028e0a4c14b8f4d1a961c7c2ce87591e09040607480e702de4b4c37391ff079205340138293064d014602280ff0ada0a0c2c1869d048e03a422f80e702de034c077819d0aa2040c1b8805100fe05dc0cc8d4b04e21f1c17e8947020228ba0ccd1ed25c2139a028c0ef008a0a0c2c1869d048e03a422f80e702de06740818371019e0e4c3b7817b25a6066415882930e821cec17881df03b60f4c2738cc900a10ac60818326848f01143eb894281df117c02281030b0e250c07787d6833b0ac402240718ac6152422584e2808b117c28980ff0b0205449158045048e0674038838f092e174c2338b80871f1544394856f0b123a9c450883122c60ee2038c04508be144c07f819d0aa2040c362858102a248ac394824700e229fc1bf930511de237c365877a80e3011422f851301fe06742c0815124561ca412385511d4e01c452e419d88be144c0ce80fe81df0e3c13a84bd0b020544284884500ea03bc2478e930896028c8b8923a891f0e3c25e858102a214242b1884500ea03bc1e084ab1afd0e3e25e858102a214241c78fe1108a01d4073848e84eb12f42c081510a1248ac308817b0eda393c22480731d26467442282f71b9a0cd44704247808a144c07f845f0e4e2a0413a8247033b16040a8922b097a14240bd876d0aca23340ce8d990526211403a80a90e9106762c08151245612f42b2866509ca04b4093819d04f509d649684c0848f02e464a82751985011622f85130ac6040c07f858102a212f4284922b0a323664149884500ea0f047a08e9309c6011412391ed089648a228cc45f0a2603fc2c08151245612f42c386651d262314422812d024e37340ce833504fe38343d644c18aa2040c51e8b8916de18f42c444958f0629d2125d191049645ba247c16f1e8111c680084f3219d117e28c8c4b0a32040c53b8b8b0aa214ec18f8bfe88ab45a4526847b16dd05160a282cc86b31cbc1ac4103820624aa1e5c85b10ba20c40cbc8130ed2065c0d4812287732de451a8bbd16e50eae1ba8ac68703389c54d436d82ce0e72164c90300e23d0c52e40d781ae084215fc2c90062083215dc0bb01722a7a159c4eb1e661824220425d89d60ee4799420d851a078c0838124838b25cc2b4410782fe196a081cf53020607142c38e190562161c081878b038a1fb40bb80e7024a250c0a881070702098c39f803f008601041dd8845041a0db412e86ff0aa22e742f08e3105060acc24789468567147422a41c582060714158c7a10505071608184711aba11c407380e9024a071470181df0562250c15984bd019e1c6442242b1857e23d20e2c2830dc6040c3b784710536250c1c085870f161ce439f81c50aa203a407381251ada034c18787d1056229ac61f84c10a760e7c4b2885d1062237c0c4911b09a62e2a158c0290b0e1e2c35186b5061e1e241279231019e01441e584cb173a18e43f186e70562008410185cd0576) (q (ReplayFast.packedGroup 6 0x1bfc08b80ff221e31ba05bc35d14d20dec26080b7053e0dac1468dd910b62174475883111be14d43ed841515324b6488d830f01fe02bc08b864f0dfe065c30782cf05161334372429f85562fb205bc0b716760d7406a80b706f613041918e2711a23f1414f885c85570dec3dc80d505560b0c56c42ab81aa02dc6438a6906ae15dc31d82791769035e132913e81ab13043d38c75016f0b0c5348b3306f61dac1ad839d10b6217440988eb035220c456b8577040a0b7466a819520fa035434782fd18de11ec2aa858516fa4bdc0c48bed016e04141558e7101ad0bf615d84c085cb13040cf8ad685bb15dc40d8bb08587067c26042bb8aee0e1c40988eb215a1e4498d81350e5223f407f42ab983e0e2400082a99bee041a14fcc8318fa183c643428b9c822b54720819f0be1065e1ae837b0736216c2bb874710ba20c43f9855b0f72065a112c2bb0e9e2852111c0bb01722e0a10ac7a5254904f656b8c77027a31d2108c1df10d107a62669318827b1c145be400b8e0a002a09cc22115ae03fc005c55b0aea0de41ae87691736006c1ce8aa30b8e364442d885d0ca2204c0d48831032a105409e8139013e00cc00589090f861ef41e98211088e0ccc41986ef053e0a2a0e9c3d926720f5a0dbca4f14c2298c2d08a4483670e442be41a3a232179c0d98f5b08920f620a8d169119e1df20a6c14d180903060ab873d052a48ac2c340458956022c02280bd86c20d6c36540458ade12ac2478045017a1c643d08330817b12ac022808b018202f43b986cb1c8244b425740bd8ade12ac2478045017a022c060827902a21d643588779106221741544151880620c442e84af08f103063c9869b0d26196c34882fd080502f63d0808b02a20d7c3c980c1034602f43b387190c7a1e2c1cb885b10ba23ac41886eb0a4247920d1c6a30d4e1e2c63d41518e1a02f438740458ade12ac24781a10f42022c193804508f21e4c3c581a302a206dc13c91370e2e46a4901839f0da607a442d885d106208540e9905d1fa60b741ad82e5058506de3c5879306be16041cb885b10ba23ac41882ab08aa0d4a0d1c78b064e1e4c07f83ef0e9610946f9835f0b02068c34d866504461a4a0d1c3270f26068c81586e70e41068e0db8fc50d89011623c808b0f2619d43d08275064e1e2c07f83ef0e96000c6f9842506be068c36383972056216c2c084c10452089478386e9264201140448ea8884b1e4c13c839f10b623ac22d84530d8a18e4212866888ab11ec3ec873a86bf133c1b086ca86a721d43c843318f161f5c177cde50aa502ae0558352818302ec06086a685571154393418586ae02e40c2422b811622520c6c55526290536384870b199902f63eb80bd029a1b2a05ec7d7017a05362ac853a817b08843eb80bd09aa15640a681210e6a0bbc0c692f1107906361108451019e135405e87d7257a0d7c115833106be02f40c682ab25e221320c6c75d0dc63bc20a6c35f029a0632060c0b901821dea24ac22101721252395c89b0caf1374026910e87330f5496d83988c83333c0e088da870b1cac32b83850c811cae1bd83770c71085610a91690e551ed626887b48e9321c42aa874885870d6c31c86c505861c9a44ac6cb0eb2245439a48758a4243e2438c35b1c82062438681210e91186e33d861a90a3010c83247178d221a4c34d866522d20bf689682fc8da71dcc2c2873a8d6339043b3442586ae109442886d28cab1c5c3888654817f1ac405f48358c5e1fdc31a46bba12e1aec85286bd213d1aee84b88350d76427241ac6b9212d01562fc8054894719fc2514201840239d47aa81f31e8d08061008e6f03ea39b2100c2011069128e1e191f680ab01547e084a290cf020498492811d2d2106420841f083a101475b485989961a62209c35d0825210643a8423081a431a251c409094516fe2df909090770e34460481989e213cc8034815a0b607d42e6480f866a39323e8c56111291cb617682cf0bc61f4222cd085212a1164781456ba53a01e48ff44138ad6104a1c1c38303390d3619292c686230d34487429391c60f5c88c88e0850f183c42e422386220a1c149855504461cb23fdc57512d90a6614c82f118b91fbe62a87db18990afe14682bf1b3d0536406880b1076212c0a647ed8b4a3a12361cb2d161a1b7c594453d82fa14f42a1817f0d86009a1a5c34b00620b1a3ecc7310e4d1f5e3ea8479063e14723eac08b09551f4602683dc86c7156c1b147c792162a623dbc43500860f6a1d7c229075d1ed620b8867229e147a335c76d260e42a44694045808a19aa3d7c0451819101e0228406808f01140234793808a44923c5c0451875128e02284a28ef70114539451f808a147a3bcc04517511dce0228bda8ecf01146144759808a30623a4c04519311cee0228c348e6b011462c472b808a2f2a393c04519951c660228c468e1f01145b5470d808a2ff2381c04518151b2e0228be68d8b011460746a7808a2e1a351c04516ed1a760228b948d37011458a4693808a2c82348c045165519a60228b648ccb01145ae465b808a2d1a250c0450941195e0228bac8c83011462f463d808a329231cc04517a117c60228c6686cb0d943ea45a3870e15dc30788ef102a15e40ca87290f5d16762ce85a303ea3fa4279908c8ba707fc0fc901a8b9b41e482581f12141168e82984f31fa5) (ReplayFast.packedGroup 6 0x20c441c8849105e39043a482790cea0a9c8b481590d3a081c3ce8f36854f1c0c23d870e82b345a4332869d01720562103c7290dfe238419b81d109aa11ec1b287030cca1d4c153820689ab1a74385870e855f1f54365873522d2202c42587350faa1b2c09080bd0fae138c157827909a908ae3ea80070d6a01142ad877509561f5c3d7822b10de14ea29bc815205107be96b81ee86bf02ac1af45198ede160c2a444f7a4260242244c55f1171111e28c83d3080a42ca206c441088e32421c9c0a9014612221a8c39306a21fcc4a68ae4816f02dc756840d215d02de05b83ff1d69123e4668698891b378423e4463904e47c42d2845f8142005c8c1445d992a17fc56d4101869e040222cc59501b10ea67fc84f120150df67e58e7f03e63f6a161d2390d32079a10ac57b09d623b401241858aee0612055c0ab0a9106f686d840b2191061618c8f5081c7116416182148143169c1e6844e808f21146cc40158faa123a003c4ab0fae001c23c845d073d001e23c835b09561f543eb86790ade1ecc1cf885d10c220c43e780070142038c058868d0d7e005402340e381fe108c00ac7d708f212ac33c839f10ba20c43ea851d22d215a400387b306b60f0400a8b0301de1e0432a853701c6118a077d13709ce13dc2c040158fae11e433c839f10ba20c43ea851d22d215a43d98007002a0682050c5670ade1234220851d22d215a41be80ef078221941078217037a19ec3bf83a90f81001e3eb8479095619e41cf885d1062216c40987b30ace15bc3ea81850d0244dc00380ff0142123422085510a3a335c8b4845f0ad2160c0778dab0a7e083a050c67909561ecc0c29137000e03fc37f856f0fae11e42a8839f10be1f3443087cf10b6204c66b845f0c9602820c2c7d708f212ac3ea85510b02061428e46798faa1e84247c48f0c7318e428e465b92e2247448f46518b2a0922325c62110a913de08b8364830b13dc0c2885c8c831dfc10b463d82ee036231cc82308f118ce23c848f1f8a1e841dc46279eb64b42238c47109ea13c47fa46238c4613d42788f348c4b026404b86788c473dbc2798f3a8c3f102473145f19cc2107478a45bf9e1e102c78a45a1a06e2d622c3c5871ee210147b645878812102c7b5457f8afe3d9420b8f6c8aff0ffc2058f668afb15f43ad87551ec115f67be87611ec515c62b28f1107fe3c322b2c40b082e3c222b1cf0b082e3c522a2c36b057d041e2ae84bd0f1a041c2a4453b8ee61b7c39d41cf8f2a073a29cc57b1c9d14d600683da8a3f0aec42d410185ba0402248c54509e616fa1cdc4910735146e36c901d0106457a230c08105b6118479f44e188821382154c3890551146686483ff217513861a786c0841f0f043b6851900e213842248097041d14560bf817d002514061b788931131133e02181d2898314bc49b83bb004912be51287991465128627a8ee0893b127420283ff2179127685a83d3219905d62ae8174892b40d41ff903089274b2c4d58326892313cc278900c88bb21744188e410aa50fee1fd862688ab0fec28f43bd87f60ef21f2c3fb07c910661fd84a0816f106405b44538c4602da20bc417016d022604480b6810f021c05b4447892602da221c51b016d110624e80b6883f107c05b44238a2a02da206c40d016d102e20580b6880b101405b4401880202da1ffc3ff016d107621180b68813107405b43618c4a02da1a7c61f016d0d2e40c836086571e0c195431186d6190217ec34f06210156204805482c315fc0b042bf864a0afa16cc56505f909c62db827085570aac16c433d867a0d2a212c5dd0f6d04762bf811c88230aac983412386d2048a139c38904e5071634081c4874f00341d342bd82320af21f7d261263e03621c7c37f071d0f4e20880b6876b156c6c842ad897a0ab4915814b00e10ea643587dc873743647fd850d06ef13d407f43619fee13d486a435f8c96152206dca9301b62c1a1abc04f016a22c21a9ca13141e286c0b387b88667215c47284870a16112429c433189f6140417b432b892a2e22145cea10516346476943018bfa0caa17ec71119d50bce41a80d981b2110c05b42e5816e18d406c42dd892202da161c45d1c210aae2b087d4853f14fc2628571004d0a760189175099a11ac727415f82be29e20b4ca33145a28c40b48a24851703ec07c8e5a8493110442080b6842b116477e84571dfd062e18080b6827b0ed405b410781520a7206ec5630ab60da441888df0492062c96c853f0c6502de05b8c3c81ab12f477740b7816e31e4260819f020e0ddc09e835b073a217456b80d501fe037410a819d18dd085609e8c7681bb13043078c7681ab04f41ad810701aa15d41e9890101ba29b2083c1071761035626080d5020e0a2c10a8bb285171e942604287873a216c3b481a90ab6208c42e883110261fec5cd4107820e31dc06a813d8f461302083c775098203543d282e5031e041c110813c82730a1c582410796fa0b9426080d507221e8c3d282c306f20a2c07f81070b1a216c40989fb053e04e463b429f990e1ee45f9410786f20d6c0008df710a600044fd8107183d0a2e260858d10ba0a7c307828a853f130442e88df0516106c637428b8f4631da06acc79016f29a406a80b706f6156c87c8b7c81ab035463b40b781aa31dc05b8c1f0ab60dec26083190752452c17987f30ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f623c87b30faa02f43eb839f10ba20c420185530ace1f543d887d7073e217c3e6885d1062216c42781a1000e147422d91690ad209d407f865b0e660b9c211813507820f8c077824b0dfe1dfc0a387650726004c25c40a980ea45fa03ec7c107562332028c0a901464592025c4c50049007e0ab80470f4e071c4a7819f020603c413d801f00a2032c0bc807d01b6012c099880f0fe1036e81c840f107e0bb440740cb812e10a414f802480a3007c3d38157129e011c373810304f6164c184873d0dae15ec21c8589090a13e40b882fd049a4c44025401f8f4e055c02380db020609ec0cf80f106121d1439e823d003e228c03083c312b61624345828d0c49007e3d38157008e036c081827b047a071c18487450e7a4cd4065801f043a02940308141262617040288133127905062c986e70f4e10e42c485ed119a05c419e868a8207055c02381c706121d1439e81410376033c08141c78132214422c410382ae0c2493f873d0e8a06ec0a087a5209e170494982b081b7055c18487450e7a1b5c99a82810f4a1b9c08180db051a103c6dd83450d66191c2c98171119a0922081c57b097a157492686b281b70a040ab8309266a1a2c06d805185021e9402386e704b2014206dc7450f4a15ec27c86b30b264932028c04705021eb42bd8157038e0c2499a8745004a14bc29f84c5264615040288179002607bc394804b033e040c07386c3162203c47af831f01b60ee20f7c62b0daa1b2410e82bc838f15ec96b81ef26461434297853f0a8208bc028817880970a043d6857b0182011c3738157199207ac025918d038e4b5c21c404b8096098a0e3c1eb038e463411e82b1833e011c373858901e213742768171020608941588f0523be03e463242b19eee3da43da8f2a844b422485087b51f55037e19582250bfe1aac782880701f2037a149c2dd081a29f2073c5370ba61732023c4e30b2a011a050c4dd221e195c2bd80010141011e02380e7253209220f4c41f080a0f4c755414f89761e9c0a7414d88823192080d08d084a41fa073c4e302ee01fc0ab80470a1a1d1433381010a52067c2609323004a0e5c07381d100da4a6c04d8851007e12740a687a7097619cc7138361064611da0a6c7ab0a020a0a073c6d701ce127408187ab0f0e224c14141038f4e139425d86731c4e216c46481031985039e89a84250012010c28f81eb0b0e026c47187ab10ae4c3c073827901b60e3c51086df1459039e13c838f06c217348d784e50e0e2532023c157008e05dc296404789c6055c916804706120c9494c80d903d605cc18783370202067c2bd88fd0a1607a41589183001a0a4c3d580e7050a0c741018867235e11040a6431d8d8612ec1d6837922962d5a181c3791462021451042b1a45a169430683db255244fc14041e991fa1e943d381e90b4a0f6c1ea80490dba215a0f4c8fd03d648b4184830f05a2460c00681d311c6215c987827906a2080c593873716ae12945a74047a45a1d1427f84f905a2460c94c80468143227c1ec80a123e1011e11180d90002011c9398652808f088c0008743008e06842c98549002e1d1439481010a520ac43d386d10dba07a406c8047020214a40ab827b0db20e2413b85ad081e075418180a1061e0c7433984e508861e64657431d84061b0c1cf885b152617fc5ac41e981b2011c3a287430e5204040ab827903d20dac11d86d7061e1fd422341e9820214a40ab8347051a0c9418e81e8868f07ac407824d068e0bf4181852b061e111e1a88203164e0e7c42d8813070a0ee62578a0a870b036c2d08a9286a319cc8d784bb0e6e0d4410042b18f560a0c1b789548203055c00084e30af6165408088fd063a1e3439e87450776460c00681a31efe1e9c8ac41a381b2068c111c2231c46107467d4223883e102467f410189c616542bd815705621e9c080850d0a1648b42618309064a05dc39185e705c90406158878109c61e9c2ca87451efe04041dd918301b20034149410189c60ac43d387451efe1cf43c0877f0b2a055c01282490a7e05c428f838525ca1c8c2f481010ca63f42080c899088615441118a7d020229ba158c4e30b2a15ec00081570d164adc1dc817120660e14012850d06760dac29f84c324fe18a43138447042e033c29d8443056115462b28563080a3c42158c2230aca158c1588f0c8a7729bc51c865d08862a0a1dcc68b064a138c2ca815702f2495406c83b90c52143228fc0430525138e00381a089ab16b414043b98bb648b430383090c5a1e9c3144397864a05c431f82cd066a4a6c2074385864a0a3418e88af0af60e8c0ab834d0c7e200c71e929b11aa0c248f383410e7a4aac93f80610f4e1abc2968cd30c990c762bd832502ae04bc3c6852d06990bbe3978a32855f28a409e8a2c854f121c42b84850466112401b802484570dd43df42078a3e482a05cc0bb01722e0209cca23144228cc2cd8a30802b1efc18c813914ed001e00383b908f2005410387d709560dec17742078fae1f5405e87750f62081c13a863301fd081e0a780070f6105662b9837b21fe3cda0a7c7d50a3a1ad40a7856d0089053e23c822b0faa02f40a7851d0fae0e141cb885d106245a42b4414f8faa08ac157814f0d8a1c9c33491690b0a0c74405832d1096245a0a7c2af0342053c3ea84ab017a0dec00a87d7072e216c42e886111d6) (ReplayFast.packedGroup 6 0x5636e81c5002a006c4654015802a310c00a8a5f0c9e1b7400a826101aa071405d8151019e04f412c41519e2e1d8477f413d863a00541588c550176193c36e812101aa05445f18751100e203440985ff0576220c85684c31896119409a88930bfa04f2130c6dd002a03540e28f0481ab310c52f849918a1006e3bf82610d0e0354097836b069208fc16340158242193c00a801b0dda0de41ad839d10ba237c96c8c928037005409086dd033e0ac43bf87850036324418e858d10b6117464a84bd111208146458c2517721ea415f8bf8803700543768120802b006c36e801514de29f41188a390efe04840e2815105964a54302860709fe0d8414942cb85721ca45408c650f310a4e0ab869482a319f433687850efe1b740e2838b1bd20f74179817102d60b2c33b82911e0a0184180829280371b7400a8a6f14fa006c5404015856229bc09083790ab229fc2748015148e0e8c52940d5863a0352090c19f142e13840cf8aef0242067c32782b1159a05442458ae082a3122c2ad88230b8e2acc1d1832e8243067c566852709c2067c3278151143a0ac450d8289087a2b94090822b141e0e8c50841518a4e054436e82e50bb214dc29683e9252914b6129831d0a0e10ec1df846d08fe0f1408c852d0a9114de18e816b07ea1422172c52702a2138436e819f15de08443b783e90a6e05ac27182e48a6f0c7406c847f078a0bdc296c53d1a25149e18e81510dba000431a82110a3e088c17b80d88a3f0c741dd813a842300940b5824882a3067c25e815104220e82262c22b14210e862218ae482a3067c25e8ae509c21b7432788cb07422bbc1588acd098a122c0a88ae0891702ec24541518aaa10f43ff81510b8e045c559854f065d131650d843d02a208ac08b8a0f0a9e2842245c7cb15d90e8634382b115ee2b4c5718231154d084610883e90dba130c30d87ab097a24c491a84f90a86150429781c5063a0ae42ec848b00fa09fa108c4c50986138436e819f042210ec124847f078a0e840aa815709fa148c28f8681126220fc3d5811d823a03c228fc4bd15ca14fc28f82b1143a2b4c55381670cb1147e3d5803523c2191479682f501590e86108819f097a2b9426186dd038a05e41cc81171262186c3d586670742187450d43a18aaa187456883a121f22a92108c4bd0a86150429f84e10dba07140cf817102d6143427f927f0872178c57782b10f2e199c04984cb09521914166821089c3067c566819f142e147c36e819f15da1dfc575837b0c9e0d6c6518dd915b62174430868110621f3c55084e108f63a4c572451f8f121b743ba87aa8a3b00cc293451b9492283c5258a4506f2067218ac315063e306a280c4bd0949014e2558053072d04e609c8a0a89bb355409c43a5842a3554511831914490c0e433820101f203ec7318e5703ea39620e2c6dd038a0c0c340828286071eac3b78303063a0714129816d02e605dc2558397097a45bc1a3924f1e86184445583cf03450c0e0b681c504a61eac271876f02e605dc0cf8303064a13fc06c8249074a11b42f184b3099a088c466871d09b913fe2ec86768607071418187aa89c70c7496e44d59ee2107473943a5849203642f184b304a60c743b7846d12b211fc1cc83eb078a018401380e50c8a02b437b80f0860705dc18e8327008e199c06080b10d3e12cc1e180d885cb24c414142c588822d5212cc7ff18a507261818a0a80370dec00d8a7e838b05b40b98177033e0c740e482590efe1e141a382c505ca0e942f182ed07ba003c1cc82831126130c294850b0df24aa40e282cf1a261a521ccc5fd1f990b960bb816d03921e140b9877f068e0b1406c830125290b1612c839905c907260bb831d039218d411180d925b6035617e80d483930b140b68177033e138c06c82490bc60fac08c86830c8613fc19284eb03920bf41cb83c901ca23320e4c68706d6178c7c781c907ba1cb495484d489ff05dc27180d90bc63e3c19380b10f55138e1629294877346ac1dc44dd957e3cb2267c31d1eb5130626084090816432a260d0d1080a437225dc611256e0ae2028cb2918ae0c6c0238c14800f0144003404b8096001a00fc01f000d0286050800688b311640034207840e001a153c2a7000d12e62cb8006802b005400344898912001a257c7d1000d085610a8006895b133c00344aba646001a254c51b000d0096012800682eb05d400344a5a432001a251c539000d0aee15d8006893b457c0034479a03a001a23bc8d7000d116e32b800683a7074c00344478e56001a21fc4a3000d10362d1800687c722d400343b18c1e001a1d5c5f7000d0e5e47e80068727192400343618762001a1a8c4dd000d0d1e8878006868b4cec003432ba3ee001a18ec57b000d0bf62ae800685cf1e9c00342dd8f4a001a158c7a3000d067e0cf8006853f12b4003427b8952001a13ac593000d098e2c7800684b3158400342538abe001a126c595000d06ce0d9800682b31cbc0ac424b800e157c301928921e61ab20e3c0070aba249a0ddc2d703f22c720d0c00706d610443d3825280d301a48e4418b80de4a120a3c43f031505060f88e7a820f00f452841038b3a07fc0f88fda81df227443c8d0081b7194400340cb8d2e001a05ec0070af6041a045c76f09960ab2003c007095501160f585bb01b1001e04580bd0d6a068400386390089)) (q (ReplayFast.packedGroup 6 0x23431a850d0c0a0c7416e85aa811b0934045c08d0812022a046c08d080a0f4c858408d811a42e200bc00f002e026a056c0ad07fe105c7d940ad9f62102c7d640ab881641fa050cab315ca2b2c3668ac0811b0ffc863408b8816105c8574085964e2d2c58d822b168501ce18e8073010a022c2d285dd1f2a05dc0b6843b0b560b7431a408b80e61b8c045830701161b8c0cf80852072014c00a831d0a1a141c0b6816b02aa0a0c93387ab08221e042a18281090618d42f282f3011a0cfc13582c7062220fc176408d8822207413b82b72392236a045c6e3010a014c00a831d056222ac286850702da05ac261871d059a18d418e850708760bb46bc8856810b01cc029812b002a0c740b88165004a1434297853f0a86130c30291d10b560b7431a843b0bba144c15e83dd024a299c987885680e7011c0ab80250a1a14bc29f854300e605c421d85dd0dc619da039c8af064a40e418e8f95069a004c0f7862e80a7014c371801a80a7014c280817101b1014e03984bd0422006c16e82e7011602140b5805281170c740b6922b0c22472c19291ea810b01cc2f384df097a084417e831d02f205540a58505010a00c4281804f055a05fc0ba854907d2113403087150399021625e821100e6137c0bc850502aa179c17e8015063a021419e8715055a022c1e483e90a4601840bf924d0439022e17e81750446003c4534085897a01cc26f8179063a055c00d821111da35540aa82e704b602141e49182810b137c0bc8157063a0bf40cf801b05ba0b9c09c85e70e3e064c0aa86ff0a4647742108b2722fe02940b3828b0b7a0ed418a4073897a084400d82dd05ce067c18e801506a20d1c1c9845b022e05cc0b881652456184403984b9008e0004111922d05a249cc0e38d5502720a2c54685bd062a1f1c2068b2e80e70d1c0b884bd042201cc0b783eb04460282039c34702ca12f4108831d24561844093817102e6045c22d839306a2006c16e82e705fa067c00b817f23060f1c08c80bd119a11340528061018201cc1a981c704ba1372039c2e7097a0a2c0e38a8d04ba355459385bd0f8e0c5200dc2fd063a006c042817102ca04b491584ab0c2201cc00086350446068c46680d908be111a039c08502ca12ac18e922b0c2204b4093812f02e205cc00d82fd033e12f400a83eb02de05fc03980d903ba0f1c08c8513017a23343d5844d014a0eac03086a906aa14a4045828b011a324405d91de811b0c7478280d509320db422e885a811702ac53e407382fe184417e920906a222943b6819b00e5021600d84bd002a0d1c25285e7010a0f24045920906c212ac30281570a46144c8e5408b897a129404283c9068e179c17e831d04220fa421483eb0232022c01b850501ca05e47ad844d0252009c3fa815d0562472a045c347097a12942f3808504220fa408c83eb08520f2400d82fd033e0c7400a839702da055c291817f1eb611348bf80a500e6018438a86f5011629f404682d50157319435d408d94fa1eac18e91110f820d7c1b8822103d60e941348d5503922892045c7ab097a0bf418e828b011644443e0835f04d20d541b8823b1aaa2a345888b2725c60c541d8885c81170b5482f879f01f203ec3308e650d72399a042c4bd094a0d1c00d831d000218d425681750422088c007800d00be3d6a00dc4bd063a006c7a18347094a000431a83cf055a084430890330345006e25e82fd063a05c40b2812f024e48ac00d8e930782083c45280d880370594255831d245618440968171002a000431a81a3044648b416880d909460f342248061011645143d583ab066a0ce49b54015863a1b7400a801b010a12f4749919d068e000431a82f702e2088a042c01500e21a043f14071802a01c433f87e280e3005436e87ab0fc6024c0428071018e0234404850d093a05ac1e280cd0491023600a800d0022003c36e860d2306004c1e282f280e3005418e80930ede006c04684b30986043c038408d802a0c7412980930ede067c40485070a1a2564261811d0a45021600a831d04a61b743d587e301261dbc00d819f03663cb4078833f03b61bf4498808d12b2021441f852303c5023600a831d0a7e11b4404813b0c0e0362042c7e3002a031c36e87ab0126006c7968373033e06cc07880b10442023409081c5093a0f14021857d071e02ac1458a7d036e021428d40ab8eb61d84767841f21c9023618e80150dba1eac3b7801b024207140cf864f207209c4055813102a2005c08e87ed228e046c04680f10f8213f409e81710289023636e86850c8a451c2a1853f015a47a413f831d002a094c36e87ab0ede01f48888277011a10e208dc01b0dba071431a91830236092208ec0171262047441f4151838a1b7400a801b01561eac13890390a46009c0a889310126078a0a8c1c50dba005400d80ab2072148c3d5876f026214fc090864f019212744718013027b05e408b813d087a314c2c6885d10620d945c8413d887a29fa098c015063a01c60358070815704ac6f482cd0d0a112425440718dba0c7429180270a120fac28f863511c60362035c25302fe44e200dc31d002a094c36e81c50bc21dfc3d5876f003648d4345920d0e3a40e41b584c309c605940aa82c7038220fc01391dd05ea02aa00dc31d002a1b743bf87ab0ede178425e82ad0e7e47b481c81c3026201c431a806b0345) (q (ReplayFast.packedGroup 6 0xbb4062833280731b5c169880324a61d8c01c406780c605ac0198085004a130c2a185410a1a12ac212804b008605c40ec806d0cbe08bc17f802705a6086404e80d10ec613b401c87611f7500e601c8761209500e601c8761200900e60328105007100ee032803a80c705ac01980850096018c009809d007a00942a184ab084a14341d9817702e213b4033810120ae3e947f481d90cbe0414032902505a600e692381a500721752033c16b006602140258063002600f401284c30a86150428684ab02ee019c829865f045e0bfc10c80d10eba423a033c16b006602140318433002a012c009803d004a150c29f852f0a1a12ac0bb817109da17cc033865f05a6020424d875d21323fac7d587e900ca3cc2040c613063a0f0c15e8eeb0439019e2198fd320aa416403286bd0eba416c24d8451080d018e01e803302d60214255842502ee011c32f90530816415a01ec16b00660214255842502ee018c01e8067080a102c1f14067807a018c3008067034e05ac0198085004a14bc2558425009614340bb817109da10cc00983e5002a21dc43d888f08aa02040478fe8810313b4300806707ca21f445b843303a210943ae80a109361a2417690a71e0a039c2e180808143019c22883c30912031405090a71e0a1af420340a181422e72047c09d084a3e9408284d30f76428401c849b054e02e4812403d80c61804033816b00660214012852f09561094025817109da00f4219801307ca005443d887f23f220b43b08763011e0b5c44b924703e23eec7c8849b265a0a9a047c433010a009429784ab084a14340529004807b018c019816b010a12ac212804302ee05c4023840b099a4464166803d1f0a3f2c80282a103e24cc201ec2cd03a20b5c01e81f101ce0a947c84063806605ac04284ab084a010c0bb8171011e018c02384cd22320b3405e81bb1f6640d486981f1012902f67c18ff71f8e3fec0fc933280c7023c019816b010a12ac212804b02e210cc009801500c61d8c7fb4063813a10cc0d380250a5e12ac21284ed00c60b5c3b18fb3020a491c40087610f76434c01c849b054e40d405cc0c50db1023e0b58033010a0094297804b0a1a12ac02183b302ee05c47d08fe70202023c2198013002a1d7484780a58936179c1538b9d018a02861738282811f133488c9021211e07d404a4085808601bc214809a81031af41fd405d8f7620940f04051863a14fc1198647039e142201dc10524460f92019c16b02ee05c40cf84ed010a00cc02384eb007601447cf8fe520a2017417083bb2115017603192d5203e0694082806f013600fc77e8029248e200440287bb1056027c7ac80eb01e6093c84385fb03c101460b885010066011c276844300a100f616b8b1c807702140378033013600fc02384eb25aa05ac0b8803b00ba093401e405180a201a61918319163d00f620b83d3008e140400a8485010200f47da405d87ea021201ec3d309a20a8401e8ef7075e41ba01ec1f1055e2d0c58f80bb05ae3b8a01dc08507ea00cc20b83d302ee0f8a019c08500de05ac0bb8171033e13b42178099085a0054047803300763e8c7d3845700ba3ca403480a104423e942e48457047a3e240f6803d10da21cc45e87c902b6459c7d4902f1f2d01a61958ed901f229ba02ecfa71f4a3e8c35e806901e20cac02e8ed88067023c042842d002a10bc0bb819f2102420c84286bd00663d6403480f10656038c77e805d94de324413c80b88067023c0bb8085085e420c216801502e23e7c0b58fe5020a42046ed851501320fa4280831d09da0174019875d0eae0894845827509f2233405e82d302ba06040098801013a01ac05287bb01c63bf407c8904817b034c6ed908109d6476c8e59051210e0b74158879722921a2c2d68f4480673e7c01980391dfa030480f408f810a145404c842f07d205ac0b884ed011e02f43b18e011fe204140649061034e0b5c031924710021d843ad90c1218609d427c88cd01ca1eec01980391e1a40c405286a12401039613a8171013a004c0ae903923960ac40c140c989da05c40b58085085e023c05e85150ec63fc408283e900de0974169815d002602748bb8f6703020174400876121820f9c81881a500721eea060c23d014102f63b18fb0811f02140b885010ec6023a050c0c9019e029423c408f89da05ac2178099085a005401d851500de05c40cf8d6b1f6a3ee422b85cf0ec23eec0508f9103da00f443987c90eb63ef413a86f1119a45fc05e868b0e460b9c15887810b720a0c1409143048e0e248d8808f04ed02f614d9039037e004c11480a51db502860b884ed02d610bc04c842d002a00ec3b08fbb0a2a17a490086a11ad60fa43b0875b1f763ef413a8b9d119a1134155403b89a21ed401d8455111a45746a883bd0b86175c2e790030142411a042c0bd010a093421c40a1a4e20a6c0e6408582d6012c05e8013004a150c29f852f0a1a0c7430281ef0cee021433387ab095e0a0a042c0bd013210dc0b5850d004a14bc18e8073231a150c302804b002614fc0f78b25002a12042a081710a02197c18381df05621e5c0428237019d02160bb8171033e0304071808501ca0b0427280a081cb03542588c4481830a0c11080c1019a07c419180d5010103362de831f0d8503063b080c120c63e7480d84d1020d03063b0832301aa41c205ec16b008e) (ReplayFast.packedGroup 6 0x216c4098384812301340078009053e014c01282e7002a0b7412988b910ae0244371800d01b602e48c1816d0975015e026800f00120a7c029802504a60b9c00a82dd00ae22e442b8091001a02e40b680cd104212ec8c140cd801e002414f8015009a0094029805710ae1b8c10840b9863a075a048c047063a0f6c29185b90a15015e024930f25d60f6c82480da8013013400780090dce014a004c3d50b4a0f5c0069183001e013425b800901b50136126800f2532009406c4045862e293c5128313148900be07c80fb0c3d003e373800f00a6067c17382dd005e2b346258c5318aa15dc36f847d17c6237419288eb0862304a017c2dd001e1b9c029830f033e0b9c022802f195a065c657402f8dce0b9c0cf800f00a600bc16e8045061e01341bc8015063a330c2aa8b051232379442d80af0172215c2ff404d86f21fca022c30f15ca2bb4022837b0fe5011618787f30dbe059c1928abc805f0b74373800f00a60c3c0cf82e7005e0c944ae896306f601144a88ae4808b0e1c8d7914b15061ea4525402f801e0b9c187819f077229dc0178a5f02ce23441ad8a81030a295a01ccae5005f286c2628a12805b282c5118a25111228ca00fc3230636293a007c6e3004a1b9c173831d0492036400f81790a0a00b401c802f0792013c00782b90d16483438e82c70b6e0cec22782750de500e637382490a0a03642f382b8805f1b9c02983dc805b1b9c012824909f63f3406c831d24620f0c291811900d5007e373802504920364173831d003e14fc2a08543098613e431382b8803f009437380d9009a059412483eb1f9a067c1738015063a014c00f825305ba0f0c08c806b004e03b4092817d24e60ccc02282b31aaa04e4066828a803f059418e850b004a1b9c06c8053005e1ca402683dd00ae007c16e80250dce014c12483eb1f9a067c18e8f3904f2033c06f802c803f00e400f405785ba16e2017c5e705ce2e72016c6e70d6a3c040bb824901b200b47348f1d0eae3c9416e80d10e96005428284f907d63c84773805709d60c9c77c92cb03f600bc0328502805f1714779802f0122484c45b83fb0bea085477c40d182ee39a416982fb05f20c947738ef903d6015c96f81fb1de620ac01784f6805b1d743738f0102ee09248ef8d271a4a398c78a87551e3e0b9c16e819f04ea05b40b98ee51db6015c269802d15ca034427688cd07d611548bf88911daa1f7c07d859e81a31d2c0d6832509de46bc33980fb0db503264a580f901fa39da060cefb1cd63c7c1168edc817f0f8462540bd8ab6156464940b99886324c3f284db0ab6222427487290e5e2ee46128bf9003a06b205bca5f05ce29fc0cb83231455029605280d5033e0ac405b80b906b602f42bb80bf14de1634885885b10ba03e415d88311872322a05fc57706b6206c24c8231017e28fc51c831918ca083452940bd942e126456d40b99502126464a40b781aa067c6488a7d0dda2baa052c0a501aa29bc649835d033e2b6c1bc92e310ba20c420a80f9173606b41d8819d19150296052819f15d629f437680d4814b126406a819f14de29f450b841314fd028625f86f108ed021e0de84c10d6e017e86384f31ffd017673e84171cfd01660f69153115900ee14185b5050100161e1832a8007017c05280b9016e48b405080bd20ea069c02c8005010e00840fb84cd035e22cc99683471f723c6c1f882510a6648e434c85ef20063dd401d800305c2041404f805c800b48b483a8253000a107c86d846b0156000c060825101fe13d480140c1800a13b418e854909f6400c17081b1105247e493787551f72495487440bd8142017c05280b9000a4c7c410800d25d6128c23580528143029485f805f01420a7c31a40a1817a02da02fc0a5017202dc002805f217e028405ec41f2175028637084b480bf22ec18e80a103a6003c006918300be16941ea8f5b088d02e67198e050bba0ba205bc0a51d624a7476140a5800a186420e8eb11a0a102475e875d1d96495473c80b704a611ac055922d00063a6c05284ed063a0a742a4802109f61c9474040b78bce24841ec800f001a22ec02f84ce8157094c235848e814b03fc12884f51d010286231889e813b461c1f885a50a69025601e90e1083a3b0201ec409083e3b22019c03d0065023e04784f109e63fca047c9111fdd02060f480b680cf0b1451540639fc613cc835404b82d6124201ec03d07fe420a01ec3df080202aa019c033211900ee83a8f7504ae439a01cc3891086103c0994033882e41fa012c03302d60214255803b0096004c01c8063007a009426185430a821094286918f0cbe08bc17f821901a21d8c3b090d280cb1b6417680c5091100ee01c8063007a00cc0b58085095610940218171008e133488c865f202641a47eb90671f3207fc04a403980c600f4019816b010a12ac212804302ee05c403380810072133488c82cd0816405c83c82a109a62ffa01cc4ed02e205ac01980850956109401e806300ce020401c80250986012c2868433002602743b1906d1fb600ec2fc91d120ed00ee082806500761fa443b887b111e115418c831b1272047c3dd40818ec63e6a01cc06700c600f40b58033010a0094261852f09561094025850d02ee05c427680470dae253c3a284330026005404e80811006494c3c380390f563e6c7c38f9d03fe053a040c5eb0db2)))) (q (q (ReplayFast.packedGroup 6 0x15fc04f80c30fc21f9c011881f037e22b42e18ff100c207940b140018012005c53e84530002000c06d802501fe05dc140828302d61674126805f029a0aa400f40178006036c00b8025033e443412681770116015c2c382db008603e476f846880430024628400384a6000c13d8041004200240cf80690c1a1854141802f090e203c054803a80df098c17b402f80d2184400482830d0218340174069800601a41e18021001209ec041828280d3000c0108009065601a4306861105020a0c0d986810f5501a60018021001201a413d80d9004a345a034c607084e4a54195402180120a0c020800304f6094c06380c5004201bc3038931042e43cc030862b095e01a46d084eb02c21eaa034c27b042e11e41fa80c5018e01a41f58027095e18ac2a380c5018e1eac0b080a704820a0408587f8814f40e419340698bb612e4257862b04f6085c1fa80c5044219c42b580ff0f56029c32d879500d20c3c25c851115ca15d462580cf079632b2034c27b23fe114424f8179061249f414d8069017e29da034c0691895029e33884af0f5602161408391007501be01080c5018e000c13d808500de009c0048171004a067c6d0818b21be00ec122833f042e182a042c02101d6000a010c0c5018e000c13d8253010a0f0c213846f012a368401080ef0322221c0f98dc6804302140208003084e094c13d80c7018a0f0c23780951b420ff41e0802107da098c079402184c6094c001827b018e031404283c3084e11bc04a916b0b5e4a148b68027008211fc6d0802110ce35541fe80ff07821524088810d022603a40539253064e002489b883b0f55029e35e82210082000c228836b059e1c743ba8599117e222c20c4095863a3f341f581190a99010604a932d012a1b6400183c304f6020c1f680408107094c0308931265d010604a80030106010445983c504f605b4070825310ae22e42498026812b000c13d80830c7a0102041c27b04a6181c21385df00c21124879808309390106001809500de10a4020802522d6169402e81ca812b00c4001827b04a603641ab83c3078a07ac36c827d146e02cc1b5823510ae22e4472888500c2183430883e907da140c16f82e306e6002414081091d1609ac9658125026a0a040d9824f01fe02541458a8d13ca204c42d80a70157163414c40a78192030204aca7d003e1aea02ec23f047a0caa01ec0611146072a001c00325aa0172001c003253200f4012805d80064a6422c403da45a498434c825101fe017407484f5082e10747594003a53a021491680030c1a48e481180fd001a00f404a83fd014e446410180ab04a6121c811807924721b4402840ab810a00043fe922d07fa48e412988cd0199029e18e83cd0a5612f408c9272812b17ac2668a370a5500f6811800d24720c74042922d007a0d1414e827d014e22cc1a3403d88ea1b3c004902300f2021491683fd1aaa02ac141889906d60cdc1934003849a00f400185eb009e07ac0e584cd146e1c6c2958611001200be14081b30f55000e01e8085245a219c0008409083e3b1408280850766000c91688670d7235541fe831d02da025427c861124e60b440178100812b0c7404a922b0a16215c47c8755040500f6042922d01c2219c327802b0a1e102420f8d010236041c2998699005e00f453c4107883e02142048d01023611b412988cd0fc61a04083411b86620942083c03d002a06b2082c69904a200f407f4101801229f207ec5e30965020621d808081e7094c08c916b00c20064224854a81d709ec06c40a580120292074c37d09ea3b2483d81f32099039e00487ab245e1e0444c40e582ee0c22071c5a91f9d037e1bc80e881bb02ec57140d5895e18dc89b40cf815e125c06787c51959033e057851107e603fc40888e92236245414187ab1866031c0b040bf88c2016484584f51fc9024631a816b0ad6179201ac6a5048a00d2007c00f09e21282007cee909e63c4a004c2dd033e033c566800f019e002404880bf05ce314a05fc0bf25d2312420a88071022204c4748cd713f62ebc60e8367223644c45bd86ff0a8a2faa05fc55b06d21da42ba872f070e0d8c1f0931b0d5623bc4798831076e205c0918194801f02fc067800f070e3152007c19f001e002437382e715a20a242888ace817f033c0cf800f00121b9c05f8ad305ce2b443ed828911de43bc56740bf98aa002437382e70e5e15e44778c5301ba02fa067c2e70012033c1ad800901aa330c068c37901a103560cf800f00120244373835b019e2a7457c8323073e217441888df1c821364571828915c9033e1ad81588013002407f4091812229fc52f80cf0f12035417790ea81ab297c1ae88d9019f297c0678a6f0aae067c16e8a33143a13a4191857506f214c2068c19d050d033e52f80cf001e067c16e86e701a22874519837905120c8c3f98a8481a3033c1ae800f05ba0244373828911b205a2067c2dd01222a245318701146102de0b5859c8123067c1588a81016e285a02ec05d083a0df201ec41f007a102427a8e7e805f219c017820080af16fc20284091e21013612984868093108c07f402d84c649ca007c00905ce108c0d64009863a003c023804d0012094c14f82dd033e00940008053099a015c04888f9009211bc06292eb07b6256406d802700f616e40168203019b1d5404a402d805a09e4593835b06da) (ReplayFast.packedGroup 6 0x31c00a8484805f0024131800b0ede0174035801300460ac43e0802e80bb00ac13d800b0a7e085c24e867f018e031405180271a0e029a015c26300160f0c1e2802b00ba028c3e08d07014e0fda02ec2630056026423683c50786002c3b7825300ba01ac05380268057098c52f800b05620d6c04c846d0c9e09ec3b7825300ca017417b802b00e2028450540658786002c032821f0132150c37d82430ff10196004800b0f2a0264236866f04a61ab416a860d00ca45f4078850d09920172051c093106d02661e283c304f602640cf80a7004e20fc0518488814f002400580970046029c0d9809e814f098c0048a5f0016025c01182b106b6228c41d80390126028653c80d11461026e00582b10135027e00582b1005d026e52f835b173603441bf409980120264214802314550266032819f01e9019613d81db0026019200ec01d0a222a0a00ed1af06b61ddc47487d30a22257a005c19f003a297c5408a1700160aec103885b148e0bac04c400b801229f450b8a7f081a29e409f800a81331c6c51c408f84c6094c13d83c1042e083c09384a4803b2a0400e8a5f14ee1ea4523401d833e285c0048a8114fa023c2bb8a5f06b6206c51f86310af21ca400e888914a502560008a2a811f29dc2888a788117002453e8a7f0e0a285a03ec06914fd01ce862851c80db094c153406984f60a22032c0090bc9018e13d83a680c310e4045405d82f6146202dc00915d501660048caa80af0024618405580122f12027c009197d012e00480e2808709cc06b404180820e1c1bc8a648083284c1bd8a1c807b0024660403380120a0a018c0a10e9900be5058a31144a0e0c516402982ee0922011c27b0005007e37f83468007000c00085a905e60f1407182490ee216dc2d8825305020a0c109801f05620dbc89b86a90e26039c23780c5012a36848f183fd1aaa089c193401f800216a417983c1078a094c14182810002038c12487710b521eac8888263003e008c6d080b504d201f2011c68b049200043b885b107fa35540b68203064e138c8d7829523c608dc181401f8ee20a44154912109d60ff2001c0010b520bcc1e285b70b621b640f58281016608d415591110b52094c02e8a3701c208ec0f584870a8e3562000c0030002008c13d801f0872020402e81b8803f008c13d80010062000c2f5804f03d61b641b5802903b600cc041801f0492009404b851505c6001c3fc802f05521d2a017c6d903d60dac0038031224209b41328616803f008c13d80010bd61b640198083005207ac0278031086a1814304801f05520a34192830523f60d0c017401f801200042f586d9004600a4019827b01061824301803b00060024011827b033e00042f586d9005200cc04181eb00e600f407f86050c0610d41b9839501c2444489b81a1108e05e409a801f05162a342ba81951026216c055803f9296032476b80fb1cd5007e00f815f1e0e4244754909b0fd642aa01ec6090c060212019d32d000100be13d800911f60c94357803d077e1824184814902a620fa014c0230782000436c81eb04f6067c00180f100520924017806501da35e41098253090e151c13582b511024ad2017c0e1000100a6129802304f6067c00080971dda45fc0708486804700040018023155a4a6406d40238012000c12680230c6a022a011c0010012000c2f581eb099a1b6438d800f0c6a036c94d894900120212007c0090f55001e004828080030024000863500460004007805b033e01b4463860902e2002413d8099000e0a0c498883f042e0b22003c0072219003e011800100060934004802f0052181400784350c69003e0cf800905060a0401280ff02e205dc019824504861274225910d02d616b431180e508e2124400782c701f20112019c19f00120a0c1408171042e121477680c5253205ac2d68115002500a60cf8009050600a414080611262177425784851dda444401d402f80120a0c01482210502009407f817708a248141378603026e0b6c35491970f2a05ac047839b09220a8c02c40298b4e16bc22488a30cde3e4c09b84788047000c01180cb0002093400485e5001202042ee92c31156094c0cf8281050606cc10987ab0eda44dc06a80e700e60aa4057846f01fe00a42538263051e00cc01f802f06e6059c40e82f11b1d00fe0fe8140806703fc1bb806309e607cc75c402f81fe002414081b30f560a0c10983a9005e188c135881d1b1e13c46c0402f81fe11c4228802f05e24c543978555195d00be7418ffd01f60152014c00905060a040d987ab226e039c062868104a6067c899803b0686098c3354023a532000600180010046092423a8146804705ac01280ff02ee000401f8003033e3bb400b806d013609ec21c82db078611fc01184910c2608bc0ea8061205e469a011c06d0012009407f800303fe0d2c141902f0c26172a00bc59d0052005a000c00301b600940bb80ff0002008c0b5859d005307fc0fc8f8d2025008e06d8177004a03fc05b80db02ee009407f816b002f005c08181f109e6419a00bd03509e63f2a000c001000609ec21c83c301b6002401280ff02ee0a04141826701060b6c309801703fe012a00bc02501fe05ac1a540018006036c0b8817700120094228801714fa114c000806d0136004401480430ae200cc0568495054206941408283033e40bc13382211146)) (q (ReplayFast.packedGroup 6 0x2af200cc00115dd004600881710031008e0008023091a2b42011c02306ea0c640c6402380022b1c6f0841a804300840298048804300040cf83a0803b00041ac8924803309ec1e08f410c82139a00bc85d1062017a009c0150912013442b85230892132c01a401184f60f0404787f705b2186a000c0330002004c1bc835b002e0ac405e800d192613a45fc819d01a23644645801101fd005e00983790056000400b8019003a0aa40068c951112309200ec35b06f2003464a801d10c62ee200cc00d17f1005e1bc8953063e21740318831192a45a41038c8a802700ac00080a5188600842ac803100ba314c158836f18aa0e1c0228bab0026304c1548b2717c601940398321100e202c069881311d60aec42590ad0fde15e4625813500721ca448b8543050a010a009c0210002310c02e8c530562315401885590e6204fc2bc80ff11de23c441887cd0dd601445f1838b1896149459340018046000400b8681011e004a00bc0010046314c03480139896144407f802500122c9a000c02306f200040098059002e067402740178002008c009805906b60ac401e857711121ea40308057004e083402a401380d2013c340808e8003008c2c6885b0026006c15d80ff03560f0413d801700022c7400c8b58802f16c40258d16802700b42c68861105e008c13d8b4f0646188400980010006082c10485b1009600940bb816b012e06d40e880ff22d6005a016c58d10ba20c4011827b187202bc21f851101fe0054195804d0912215c1e284490a4600d403684cb226e003a011c023005a4a6412680db01b248b421180ff008e014c266802f00ea219c2218b4e805f013c010805704560162011c02b031e008c016c0250091008e89b868105620934129802d090a013442b84492532036c0548023006e00fc01e872f0e6203fc0238056805b0934016913711f2006c024402da5320362015c76f0eda003a011c0d9044601d4011806f005a112405485f109aa00ac489860d005d01ae1e2806b0a45008e13188f680130024011400b81ba002a001c009000501ae131806a80eb11040054073861a002a033c009033100fe01f800a80cb1d4400540639bca002a030c63b0015017e720800a80bb45840054051830e002a022c2050015010623d800a8077100c005403984c617fa01ac2630a1500c605d800a805f0024354402b81ee002a014c00915ed009e0048c04803b0024648401b8012006a009c00b001201fc0118088801b328c005ca5f033e0d6c0068041001629bc26b839d10b621744188517142e2a0400488eb102629f43b581a900e50036158800c80231bfc1c9400d94fe00240058a6f14fa08c451c85590ede162c47487d31c4e23fc7ec800d141613a4510400d94460aa450f400b80160ac452f800d033e022c51c400d8012098c005876f0026009c00e8635005600341fc825109f6079c19a83410686009422c84cd02360c2a006c00d00220094004800d002600a2008c01d002609341f7400d803a009c009809d04c6009c00984cd0056002c0178011001a031c1e880b90146079c4078473002900be0048027002600ac005801d245a0f6c2d282d1010900ae0058013003a009c91c902300f2138c0008443145900a631a8458803b0024009863501b600240058013004e00ac0cf82550ebe13340148a5f056229f4126816b004a05c453c82cd235e00741cd879509821ae4043402b80260232014c013049a4a6401440278016004c013802b084629e2015c2630ede0ab2013c009004e006e126801a804f004c01392990de2000453c8699049a036c0b5802e804f093400482630026002c31a87970f2a228c01383cd1076024c42c8a79049205ac01585b1000200be0048a7d069e019c02f402b801218d412481710061009e131835105860182009c00b00260ac403e4019878209ec15880190f2a009c015802f0b4a176c68b402f84c61c7c10f832500ed00ae2d891991a2d009e1e0827b0972174433f842a8033098c1c683c104f6228c0f3891b10761d0449789310bb612e2009c00904c600640058a5f0026009c3b7825312b202c4499873900020ac41108a7d033e40e402281c88033098c015843f04f6006404180270016228c41d8a7900260ac40cf8f790072026c1c8821312ea06ca00cc013003209ec2d884c7052e45ac025824902d6097a015c263002600640be800b04f61dbc04a85b1098e45ac939804b00c1009e009817d00161dbc3cd80270056044c11b402b84c60024009801904a6002c3b7827b004e00bc94282b10f3605f493980610cc6092c6fb9199235e00aa017c263001225640a580508057098c004800b0f2a00640be827b0ede29e4942839b022249cc0488060804f098c005876f0562004c3ca879b004e09ec21f871d0106198c3068439049200ac42b850714f200bc8d7816b073500be0b592ca8057098c0be800b05621dbc129846d05ee25640868111022629e41cd823924b646ba013c00905aa043c6fb868a8027002452f800b056209ec015802f033e004c242843f2302193c21582d5028601c400e8a78802700240cf800b005e1e540158a5f056209ec06380c506b6009c0098e350046036453c809f006a11e42228a0b145a119c518402f833e098c004800b0ede0174035802b04f6004c040802f0f2e018c013807500f600ea031c27b00c6) (q (ReplayFast.packedGroup 4 0xe02001c001159a001c001827b00160dec9038007000609ec42e883100be000456d400b80022b4c57180170065000e0008aef0002000c398872f01fe011c561400780022b34000800701fe014c572800b06f60034007800100622b6a007c00100160dec00380ff00a62b9400a802100061ca400680af10ae12242428035078a148a006c35b0aaa1642005c0010042001c07f8ad30066014c00a885d15ca20c446f9169187211f455e80af00162be4208806d10ae12143b6806a800f0004001802109da1cbc00e8ad300662174418805f15c600ac007801115ca45a40208abd154e0aa4003400380060004566400380020064033800100321a34001832906f6059c017885d106200ec571802d15ea00940ab804704f6003c02980150732086c57282ab004d000e000801f005200cc42e885f001a0d6c41887cd15c600b457a801b157a00e457285550006062201cc00107620e2c57c401b800200cc0168af510ba20c48b4801b15c9007e2d9800110b623ac7a480ff0f22148442f87cd10ba20c401b800d06b6062456d80038002045c001827b008e0d3c5618319186e1d9400f8ae480070004012802100062a4a01bc00100b5006600c8033a40e00be0008e2706f62a7200cc0df10b623ac3c78018805b0004211800f002214445724027a2d2) (ReplayFast.packedGroup 2 0x33e000456680050562000a002c001000e001401b805d15b5001e00380058002000c00582b1000a01a457640058002000c005827b05622b94007802500e2002400280af004600341d1832d0759001613d800506560f14009400f80022b9428880fe80170934010400780022b8402f883110ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33810 : (runProg 6 (evenMask 217) (s33810,get4 s33810 0) p33810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h72 h76 h80 h84 h88 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,Z7375,(R u1 Z3 1)⟩,⟨Z1005,Z4696,Z1005,Z1005⟩,⟨Z1821,(R (R Z5626 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z147,Z3665,Z7689,Z147⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R (R Z4882 u39 39) u72 72) u103 103),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨Z1971,Z5773,Z1971,Z1971⟩,⟨Z2780,Z6774,Z2780,Z2780⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4009 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1406,(R Z5317 u84 84),Z1406,Z1406⟩,⟨Z2233,Z6008,Z2233,Z2233⟩,⟨(R u60 Z2947 60),Z6986,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4483 u39 39) u103 103),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1566 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6258,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3197 128),Z7175,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z7513,(R u65 Z29 65)⟩,⟨Z1095,(R (R Z4786 u72 72) u84 84),Z1095,Z1095⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u60 Z2646 60),Z6596,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,Z7720,(R u1 Z200 1)⟩,⟨Z1321,(R (R Z5214 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2051 u39 39),Z5806,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2815,Z6831,Z2815,Z2815⟩⟩,⟨⟨(R u14 Z478 14),Z4202,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 Z1428 60),(R Z5358 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2297 45),Z6070,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z7028,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4556,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5516,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2498 49),Z6372,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u128 Z3292 128),Z7239,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z7542,(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),(R Z4824 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1869 u108 108),(R Z5716 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z6674,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3817,Z7756,(R u14 Z267 14)⟩,⟨Z1349,Z5249,Z1349,Z1349⟩,⟨(R u109 Z2116 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6861,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z7085,Z3043,Z3043⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨Z1749,(R (R Z5560 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,Z7307,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7591,(R u1 Z101 1)⟩,⟨(R u88 Z1175 88),(R (R Z4852 u72 72) u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,(R (R Z5753 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2757,Z6723,Z2757,Z2757⟩⟩,⟨⟨Z321,Z3875,Z7806,Z321⟩,⟨Z1380,Z5283,Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z5964,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z2883 128),Z6923,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z558,Z4366,Z558,Z558⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5401 u84 84),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2358 109),Z6190,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7125,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z962,(R (R Z4646 u39 39) u103 103),Z962,Z962⟩,⟨(R Z1787 u39 39),(R Z5598 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z6502,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,Z7329,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,Z7390,(R u1 Z11 1)⟩,⟨(R Z1014 u24 24),Z4732,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1825,(R (R Z5631 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6558,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z160,Z3691,Z7694,Z160⟩,⟨(R u29 Z1267 29),(R Z4903 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,Z5788,Z1975,Z1975⟩,⟨Z2785,Z6796,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,(R Z5335 u84 84),Z1410,Z1410⟩,⟨(R Z2237 u108 108),Z6016,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z2959 60),Z6992,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4506,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5480,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6274,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z7519,Z35⟩,⟨Z1114,(R (R Z4790 u72 72) u84 84),Z1114,Z1114⟩,⟨Z1848,Z5675,Z1848,Z1848⟩,⟨Z2660,Z6612,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7725,(R u65 Z233 65)⟩,⟨Z1328,(R (R Z5227 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2067,(R (R Z5818 u39 39) u103 103),Z2067,Z2067⟩,⟨(R Z2834 u103 103),Z6837,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4223 u39 39) u103 103),Z495,Z495⟩,⟨(R u29 Z1468 29),(R (R Z5366 u84 84) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z6082,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4560 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5527,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7244,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7553,(R u65 Z68 65)⟩,⟨Z1139,(R Z4831 u72 72),Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R Z5724 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6682,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3823,Z7771,(R (R Z294 u72 72) u78 78)⟩,⟨Z1355,Z5257,Z1355,Z1355⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨(R u128 Z2871 128),Z6872,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4296 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),(R Z5386 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6148,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u124 124),Z7091,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4626 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,(R (R Z5565 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,Z7312,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7602,(R u65 Z115 65)⟩,⟨(R u88 Z1181 88),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1950,Z5757,Z1950,Z1950⟩,⟨Z2764,Z6728,Z2764,Z2764⟩⟩,⟨⟨Z343,Z3879,Z7834,Z343⟩,⟨Z1384,(R (R Z5287 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2187,Z5976,Z2187,Z2187⟩,⟨Z2893,Z6930,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z594 76),(R Z4426 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5432 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2381 u78 78),Z6210,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7134,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z984 u84 84),Z4652,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R Z5606 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6514,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,Z7347,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7491,(R u65 Z21 65)⟩,⟨Z1065,(R Z4772 u72 72),Z1065,Z1065⟩,⟨(R u44 Z1829 44),(R Z5653 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2615 113),Z6570,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3732,Z7703,(R Z165 u12 12)⟩,⟨(R u93 Z1287 93),(R Z5199 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,(R (R Z5792 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2794,Z6803,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z447 65),(R Z4024 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1414,Z1414⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6024,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z2978,Z7003,Z2978,Z2978⟩⟩,⟨⟨Z741,(R (R (R Z4522 u39 39) u96 96) u103 103),Z741,Z741⟩,⟨(R u93 Z1594 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),Z6350,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3234 u64 64),Z7209,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7525,(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R (R Z4797 u72 72) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,(R (R Z5683 u39 39) u103 103),Z1856,Z1856⟩,⟨(R Z2677 u84 84),Z6654,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u14 Z249 14),Z3793,Z7735,(R u14 Z249 14)⟩,⟨Z1335,Z5234,Z1335,Z1335⟩,⟨(R Z2077 u103 103),(R (R Z5823 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2838 u103 103),Z6843,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z505,Z4248,Z505,Z505⟩,⟨(R u29 Z1477 29),(R Z5373 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3006 60),Z7057,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5543 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6392,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7251,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z7578,Z87⟩,⟨Z1160,(R Z4839 u72 72),Z1160,Z1160⟩,⟨Z1924,(R (R (R Z5728 u39 39) u96 96) u103 103),Z1924,Z1924⟩,⟨Z2736,Z6694,Z2736,Z2736⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3830,Z7783,(R (R Z299 u72 72) u78 78)⟩,⟨Z1359,(R Z5266 u96 96),Z1359,Z1359⟩,⟨(R u44 Z2151 44),Z5864,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6887,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4308 u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6156,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3051,Z7098,Z3051,Z3051⟩⟩,⟨⟨Z936,(R (R Z4631 u39 39) u103 103),Z936,Z936⟩,⟨Z1757,Z5580,Z1757,Z1757⟩,⟨(R u49 Z2529 49),Z6438,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7609,(R u65 Z125 65)⟩,⟨Z1186,(R Z4869 u72 72),Z1186,Z1186⟩,⟨Z1961,(R (R Z5762 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2772,Z6737,Z2772,Z2772⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3883,Z7846,(R (R Z350 u72 72) u103 103)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨(R u44 Z2197 44),Z5988,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2921 113),Z6953,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4444,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5448,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2386 45),Z6224,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7146,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z991,Z4666,Z991,Z991⟩,⟨(R Z1812 u103 103),Z5611,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z6524,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,Z7356,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7496,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z4777 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),(R Z5658 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2628,Z6582,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z182 76),Z3741,Z7709,(R u76 Z182 76)⟩,⟨Z1304,(R Z5203 u84 84),Z1304,Z1304⟩,⟨Z2046,Z5797,Z2046,Z2046⟩,⟨(R Z2808 u39 39),Z6812,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4034 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1420 60),(R Z5353 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6058,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z2990,Z7014,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),(R Z4538 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z6362,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3245 128),Z7218,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7536,(R u1 Z43 1)⟩,⟨Z1128,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z5698,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z6662,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z261 14),Z3800,Z7742,(R u14 Z261 14)⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5828 u39 39) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2843,Z6854,Z2843,Z2843⟩⟩,⟨⟨Z525,(R (R Z4269 u84 84) u96 96),Z525,Z525⟩,⟨(R u93 Z1486 93),(R Z5377 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6116,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z7062,Z3037,Z3037⟩⟩,⟨⟨Z904,Z4600,Z904,Z904⟩,⟨Z1734,(R (R Z5551 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2516 113),Z6408,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,Z7278,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7583,(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),(R Z4848 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R Z5733 u96 96),Z1937,Z1937⟩,⟨Z2749,Z6718,Z2749,Z2749⟩⟩,⟨⟨Z306,Z3866,Z7794,Z306⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R u88 Z2879 88),Z6906,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z550,Z4342,Z550,Z550⟩,⟨(R u29 Z1502 29),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6178,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u60 Z3061 60),Z7118,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z957,(R (R Z4636 u39 39) u103 103),Z957,Z957⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6494,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z7324,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7620,(R u65 Z129 65)⟩,⟨(R u88 Z1231 88),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1966,(R (R Z5767 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2776,Z6759,Z2776,Z2776⟩⟩,⟨⟨Z357,Z3939,Z357,Z357⟩,⟨Z1395,Z5312,Z1395,Z1395⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R u113 Z2934 113),Z6968,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4452,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1556 29),(R Z5462 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2407 u39 39),Z6242,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R Z3181 u64 64),Z7161,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z998,Z4688,Z998,Z998⟩,⟨(R Z1817 u103 103),(R (R Z5617 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3413,Z7366,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z7383,(R u1 Z4 1)⟩,⟨Z1009,Z4702,Z1009,Z1009⟩,⟨Z1822,(R (R Z5627 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z148,Z3675,Z7691,Z148⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R Z4887 u72 72),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨Z1972,Z5775,Z1972,Z1972⟩,⟨Z2781,Z6777,Z2781,Z2781⟩⟩,⟨⟨Z406,(R Z4010 u72 72),Z406,Z406⟩,⟨Z1407,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨Z2953,Z6987,Z2953,Z2953⟩⟩,⟨⟨(R u14 Z689 14),Z4486,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6260,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3198 128),Z7179,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7514,(R u65 Z30 65)⟩,⟨Z1101,(R (R Z4787 u72 72) u84 84),Z1101,Z1101⟩,⟨(R u44 Z1838 44),Z5671,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2647,Z6606,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7721,(R u65 Z221 65)⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨(R Z2052 u39 39),Z5807,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2822,Z6833,Z2822,Z2822⟩⟩,⟨⟨(R Z483 u12 12),Z4206,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1431 60),(R (R Z5363 u84 84) u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2299 45),Z6072,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),Z7029,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z830,(R (R Z4557 u39 39) u103 103),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3293 128),Z7240,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,Z7543,(R u65 Z65 65)⟩,⟨(R u88 Z1136 88),(R Z4826 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1870 u108 108),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z3818,Z7757,Z270⟩,⟨Z1350,(R (R Z5250 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6869,Z2867,Z2867⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5383 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6136,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z7086,Z3044,Z3044⟩⟩,⟨⟨Z927,(R (R Z4621 u39 39) u103 103),Z927,Z927⟩,⟨Z1750,(R (R Z5561 u39 39) u103 103),Z1750,Z1750⟩,⟨Z2522,Z6420,Z2522,Z2522⟩,⟨Z3325,Z7309,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7594,(R u1 Z102 1)⟩,⟨(R u88 Z1177 88),(R (R Z4857 u72 72) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1946,Z5754,Z1946,Z1946⟩,⟨Z2758,Z6725,Z2758,Z2758⟩⟩,⟨⟨(R Z322 u39 39),Z3876,Z7810,(R Z322 u39 39)⟩,⟨Z1381,Z5284,Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z5966,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6924,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨Z564,(R (R Z4390 u39 39) u103 103),Z564,Z564⟩,⟨(R u29 Z1507 29),(R Z5408 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z6192,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7126,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z979,(R (R Z4647 u39 39) u103 103),Z979,Z979⟩,⟨(R Z1788 u39 39),(R (R (R Z5600 u39 39) u96 96) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6504,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,Z7330,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7393,(R u1 Z18 1)⟩,⟨(R Z1015 u24 24),(R (R Z4768 u72 72) u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z1826 44),Z5633,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),Z6560,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3694,Z7695,(R Z162 u12 12)⟩,⟨Z1278,(R Z5195 u84 84),Z1278,Z1278⟩,⟨Z1976,(R (R Z5789 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2786,Z6798,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z5340 u84 84),Z1411,Z1411⟩,⟨(R Z2238 u108 108),Z6018,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z2962 60),Z6993,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4510,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2469 128),Z6280,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3229,Z7205,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7520,(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,(R (R Z5680 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2666,Z6616,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7728,(R u65 Z239 65)⟩,⟨Z1329,Z5229,Z1329,Z1329⟩,⟨Z2068,(R (R Z5819 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2835,Z6839,Z2835,Z2835⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4224 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1470 29),(R (R Z5368 u84 84) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6084,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3000 60),Z7050,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4561,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7245,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7554,(R u65 Z69 65)⟩,⟨Z1140,(R Z4836 u72 72),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),Z6683,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3824,Z7772,(R (R Z295 u72 72) u78 78)⟩,⟨Z1356,(R Z5259 u96 96),Z1356,Z1356⟩,⟨Z2136,Z5846,Z2136,Z2136⟩,⟨Z2872,Z6875,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z542 76),(R Z4298 u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),(R Z5388 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6150,Z2329,Z2329⟩,⟨(R Z3048 u124 124),Z7092,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4627 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,Z5567,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3331,Z7314,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7603,(R u65 Z116 65)⟩,⟨(R u88 Z1182 88),(R Z4861 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨Z2768,Z6729,Z2768,Z2768⟩⟩,⟨⟨(R Z347 u72 72),Z3880,Z7835,(R Z347 u72 72)⟩,⟨Z1385,(R (R Z5288 u39 39) u103 103),Z1385,Z1385⟩,⟨(R Z2188 u108 108),Z5978,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2895 49),Z6948,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4438 u39 39) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7137,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z985 u84 84),Z4654,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R Z5607 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6516,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3384,Z7350,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7492,(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R Z4773 u72 72) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6572,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3733,Z7706,(R Z166 u12 12)⟩,⟨(R u93 Z1292 93),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R (R Z5794 u39 39) u103 103),Z2043,Z2043⟩,⟨Z2796,Z6807,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),(R Z4028 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1415,(R Z5345 u84 84),Z1415,Z1415⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6030,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z2979,Z7007,Z2979,Z2979⟩⟩,⟨⟨Z743,(R (R (R Z4523 u39 39) u96 96) u103 103),Z743,Z743⟩,⟨(R u93 Z1595 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6352,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R Z3235 u64 64),Z7212,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7531,(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),(R (R Z4798 u72 72) u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1857,(R (R Z5685 u39 39) u103 103),Z1857,Z1857⟩,⟨(R (R Z2678 u84 84) u124 124),Z6656,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z3794,Z7736,(R u14 Z256 14)⟩,⟨Z1337,Z5238,Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5824 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),Z6846,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z510 u78 78),Z4250,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2316 109),Z6096,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3009 60),Z7058,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4592 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5547,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7259,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7579,Z88⟩,⟨Z1161,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1161,Z1161⟩,⟨Z1928,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1928,Z1928⟩,⟨Z2737,Z6696,Z2737,Z2737⟩⟩,⟨⟨Z300,Z3854,Z7784,Z300⟩,⟨Z1360,(R Z5267 u96 96),Z1360,Z1360⟩,⟨(R u44 Z2152 44),Z5868,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u88 Z2876 88),Z6890,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4311 u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6158,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3054 60),Z7099,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z941,(R (R Z4632 u39 39) u103 103),Z941,Z941⟩,⟨Z1758,(R Z5587 u96 96),Z1758,Z1758⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,Z7321,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7610,(R u65 Z126 65)⟩,⟨Z1187,(R Z4871 u72 72),Z1187,Z1187⟩,⟨Z1962,(R (R Z5763 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2773,Z6740,Z2773,Z2773⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3885,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨(R u44 Z2198 44),Z5990,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2927 113),Z6956,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4446,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1553,(R Z5455 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6226,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7150,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z992,Z4670,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5613,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6527,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3397,Z7360,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7498,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z4782 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z5661 u96 96),Z1834,Z1834⟩,⟨(R u60 Z2642 60),Z6584,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3750,Z7710,(R (R Z190 u72 72) u84 84)⟩,⟨Z1307,(R Z5206 u84 84),Z1307,Z1307⟩,⟨Z2048,Z5798,Z2048,Z2048⟩,⟨Z2809,Z6813,Z2809,Z2809⟩⟩,⟨⟨(R u14 Z466 14),(R Z4042 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 Z1422 60),(R Z5354 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6060,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z2991,Z7022,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),(R Z4546 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5499,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6366,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3246 128),Z7221,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7537,(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),(R Z4806 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1866 u108 108),Z5701,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3810,Z7743,(R u14 Z262 14)⟩,⟨Z1344,Z5245,Z1344,Z1344⟩,⟨(R u45 Z2084 45),(R (R Z5830 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6857,Z2846,Z2846⟩⟩,⟨⟨Z528,(R (R Z4270 u84 84) u96 96),Z528,Z528⟩,⟨(R u93 Z1487 93),(R Z5378 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6126,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,Z7066,Z3038,Z3038⟩⟩,⟨⟨Z906,Z4602,Z906,Z906⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7280,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7585,(R u1 Z92 1)⟩,⟨(R Z1171 u24 24),(R (R Z4849 u72 72) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1939,(R Z5736 u96 96),Z1939,Z1939⟩,⟨Z2750,Z6720,Z2750,Z2750⟩⟩,⟨⟨Z308,Z3868,Z7803,Z308⟩,⟨Z1370,(R (R Z5277 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2179,Z5958,Z2179,Z2179⟩,⟨(R u128 Z2880 128),Z6911,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z551,Z4345,Z551,Z551⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5397 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6180,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7119,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z958,(R (R Z4642 u39 39) u103 103),Z958,Z958⟩,⟨Z1762,Z5593,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3355,Z7326,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7621,(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R (R Z4878 u39 39) u72 72) u103 103),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨Z2777,Z6766,Z2777,Z2777⟩⟩,⟨⟨Z360,(R (R Z3986 u72 72) u84 84),Z360,Z360⟩,⟨Z1396,(R Z5314 u84 84),Z1396,Z1396⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u113 Z2939 113),Z6969,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5463 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6244,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3182 u64 64),Z7165,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z999,Z4689,Z999,Z999⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6538,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,Z7385,(R u1 Z5 1)⟩,⟨(R Z1010 u24 24),Z4714,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z1823 44),(R (R Z5628 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2603 113),Z6552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z153,Z3679,Z7692,Z153⟩,⟨Z1254,(R Z4888 u72 72),Z1254,Z1254⟩,⟨Z1973,Z5779,Z1973,Z1973⟩,⟨Z2782,Z6793,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),(R Z4013 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R (R Z5329 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨(R u60 Z2957 60),Z6989,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4490,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z5475,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2433 u103 103),Z6270,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u128 Z3199 128),Z7182,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7516,(R u65 Z32 65)⟩,⟨Z1102,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1102,Z1102⟩,⟨Z1845,(R (R Z5672 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u60 Z2648 60),Z6608,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z7723,(R u65 Z227 65)⟩,⟨Z1323,Z5220,Z1323,Z1323⟩,⟨(R Z2053 u39 39),Z5810,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2828,Z6834,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z488 76),Z4220,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),(R (R Z5364 u84 84) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2300 45),Z6078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,Z7034,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4558 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5524 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3298 128),Z7242,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,Z7544,(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),(R (R Z4827 u72 72) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1871,(R Z5718 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6678,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3820,Z7761,Z283⟩,⟨Z1353,Z5252,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5841,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2868 128),Z6870,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4288 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5384 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6138,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z7087,Z3045,Z3045⟩⟩,⟨⟨Z929,(R (R Z4623 u39 39) u103 103),Z929,Z929⟩,⟨Z1751,(R (R Z5562 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,Z7310,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7597,(R u1 Z103 1)⟩,⟨(R u88 Z1179 88),(R (R Z4858 u72 72) u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1947,Z5755,Z1947,Z1947⟩,⟨Z2760,Z6726,Z2760,Z2760⟩⟩,⟨⟨(R Z323 u39 39),Z3877,Z7815,(R Z323 u39 39)⟩,⟨Z1382,(R (R Z5285 u39 39) u103 103),Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z5968,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2885 88),Z6926,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4418,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5411 u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2361 109),Z6198,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7128,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z980,Z4649,Z980,Z980⟩,⟨Z1789,(R Z5601 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6510,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,Z7343,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7395,(R u65 Z19 65)⟩,⟨Z1042,(R Z4769 u72 72),Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z5645,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2613 113),Z6562,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3726,Z7699,(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),(R Z5196 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R (R Z5790 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2787,Z6800,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R (R Z5341 u84 84) u96 96),Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6020,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2964,Z6995,Z2964,Z2964⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4514 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1592 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2470 80),Z6284,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3231,Z7206,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z7522,(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),(R (R Z4792 u72 72) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R (R Z5681 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2675 u124 124),Z6620,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z244,Z3769,Z7730,Z244⟩,⟨Z1330,Z5230,Z1330,Z1330⟩,⟨Z2070,(R (R Z5821 u39 39) u103 103),Z2070,Z2070⟩,⟨(R Z2836 u103 103),Z6840,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z500 76),Z4226,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),(R (R Z5371 u84 84) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6088,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3003 60),Z7054,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4589 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5537 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),Z7248,(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,Z7555,(R u65 Z70 65)⟩,⟨Z1146,(R Z4837 u72 72),Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6684,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3825,Z7773,(R Z296 u72 72)⟩,⟨Z1357,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1357,Z1357⟩,⟨(R u44 Z2138 44),Z5848,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u88 Z2873 88),Z6876,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4300 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),(R Z5389 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6152,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3049 u124 124),Z7093,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4628 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,Z5573,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6434,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3333,Z7316,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7606,(R u65 Z117 65)⟩,⟨(R u88 Z1183 88),(R Z4866 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1956,Z5760,Z1956,Z1956⟩,⟨Z2769,Z6734,Z2769,Z2769⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3881,Z7840,(R (R Z348 u72 72) u103 103)⟩,⟨Z1388,(R (R Z5290 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u49 Z2908 49),Z6950,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4439 u39 39) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7139,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4656,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1801,(R (R Z5609 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2574,Z6518,Z2574,Z2574⟩,⟨Z3385,Z7351,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7493,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4775 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R Z5656 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6578,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3735,Z7707,(R Z167 u12 12)⟩,⟨(R u93 Z1293 93),(R Z5201 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(R (R Z5795 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2802,Z6808,Z2802,Z2802⟩⟩,⟨⟨Z455,(R Z4030 u72 72),Z455,Z455⟩,⟨(R u60 Z1417 60),(R Z5347 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6036,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z2982,Z7010,Z2982,Z2982⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z4524 u39 39) u96 96) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1604 u96 96),Z5489,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6358,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3242 128),Z7213,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,Z7533,(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),(R (R Z4802 u72 72) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,Z5688,Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u124 124),Z6658,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z257,Z3795,Z7738,Z257⟩,⟨Z1341,(R (R Z5239 u39 39) u103 103),Z1341,Z1341⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5826 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2840,Z6848,Z2840,Z2840⟩⟩,⟨⟨Z512,(R Z4254 u84 84),Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z5375 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6102,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,Z7059,Z3012,Z3012⟩⟩,⟨⟨Z883,Z4593,Z883,Z883⟩,⟨Z1723,Z5549,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z7580,(R u1 Z89 1)⟩,⟨Z1165,(R Z4842 u72 72),Z1165,Z1165⟩,⟨Z1931,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1931,Z1931⟩,⟨Z2743,Z6704,Z2743,Z2743⟩⟩,⟨⟨Z302,Z3860,Z7785,Z302⟩,⟨Z1362,Z5268,Z1362,Z1362⟩,⟨Z2156,Z5935,Z2156,Z2156⟩,⟨(R u128 Z2877 128),Z6895,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4326 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6170,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7101,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z953,(R (R Z4634 u39 39) u103 103),Z953,Z953⟩,⟨Z1759,Z5588,Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z6442,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,Z7322,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7618,(R u65 Z127 65)⟩,⟨Z1193,(R Z4875 u72 72),Z1193,Z1193⟩,⟨Z1963,(R (R Z5764 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2774,Z6742,Z2774,Z2774⟩⟩,⟨⟨(R Z352 u103 103),Z3886,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨(R u44 Z2199 44),Z5992,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2928 113),Z6957,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4448,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1554 29),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,Z7158,Z3158,Z3158⟩⟩,⟨⟨Z993,Z4674,Z993,Z993⟩,⟨(R Z1814 u103 103),Z5615,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3399,Z7362,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7499,(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R Z4783 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1835 44),(R Z5662 u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 Z2643 60),Z6588,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z194,Z3756,Z7718,Z194⟩,⟨Z1315,(R Z5207 u84 84),Z1315,Z1315⟩,⟨Z2049,Z5800,Z2049,Z2049⟩,⟨(R Z2810 u39 39),Z6815,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4046 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1424,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1424,Z1424⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6064,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R Z2993 u124 124),Z7024,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z776,(R Z4550 u96 96),Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5501,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),Z6368,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3256,Z7224,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z7540,(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R Z4812 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1867,Z1867⟩,⟨(R u49 Z2688 49),Z6666,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z263,Z3813,Z7745,Z263⟩,⟨Z1347,Z5246,Z1347,Z1347⟩,⟨(R u109 Z2110 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6858,Z2852,Z2852⟩⟩,⟨⟨Z530,(R Z4277 u84 84),Z530,Z530⟩,⟨(R u93 Z1488 93),(R Z5380 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6128,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩,⟨⟨Z907,Z4603,Z907,Z907⟩,⟨Z1736,Z5554,Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7281,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,Z7586,(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),(R (R Z4850 u72 72) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,(R Z5742 u96 96),Z1940,Z1940⟩,⟨Z2754,Z6721,Z2754,Z2754⟩⟩,⟨⟨Z314,Z3873,Z7804,Z314⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨Z2180,Z5960,Z2180,Z2180⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6915,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨Z554,Z4354,Z554,Z554⟩,⟨(R u29 Z1504 29),(R Z5398 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7120,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z959,(R (R Z4643 u39 39) u103 103),Z959,Z959⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6498,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z7327,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z7625,Z139⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1968,Z5770,Z1968,Z1968⟩,⟨Z2778,Z6769,Z2778,Z2778⟩⟩,⟨⟨Z366,(R Z4002 u72 72),Z366,Z366⟩,⟨Z1401,(R Z5315 u84 84),Z1401,Z1401⟩,⟨Z2231,Z6000,Z2231,Z2231⟩,⟨Z2942,Z6982,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4466,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6250,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,Z7170,Z3183,Z3183⟩⟩,⟨⟨Z1003,Z4692,Z1003,Z1003⟩,⟨Z1819,Z5620,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6540,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3418,Z7368,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,Z7386,(R u1 Z9 1)⟩,⟨(R Z1011 u24 24),Z4730,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1824,(R (R Z5630 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6556,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z157,Z3689,Z7693,Z157⟩,⟨(R u29 Z1255 29),(R Z4890 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5784,Z1974,Z1974⟩,⟨Z2784,Z6795,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z415 1),(R Z4014 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z6014,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z2958 60),Z6990,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4492,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),Z5476,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3209,Z7202,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7518,(R u65 Z34 65)⟩,⟨Z1112,(R (R Z4789 u72 72) u84 84),Z1112,Z1112⟩,⟨Z1847,Z5674,Z1847,Z1847⟩,⟨Z2651,Z6610,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z7724,(R u65 Z232 65)⟩,⟨Z1327,Z5221,Z1327,Z1327⟩,⟨(R Z2055 u39 39),(R (R Z5817 u39 39) u103 103),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2831,Z6836,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4222 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2303 45),Z6080,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2998 u124 124),Z7039,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4559 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3304 128),Z7243,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7552,(R u65 Z67 65)⟩,⟨Z1138,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1138,Z1138⟩,⟨(R Z1894 u39 39),(R Z5720 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3821,Z7770,Z292⟩,⟨Z1354,Z5256,Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z5843,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2870 88),Z6871,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4292 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1493 93),(R Z5385 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6146,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3046 u124 124),Z7089,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4624 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,(R (R Z5564 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7311,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7599,(R u1 Z104 1)⟩,⟨(R u88 Z1180 88),(R Z4859 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1948,Z5756,Z1948,Z1948⟩,⟨Z2763,Z6727,Z2763,Z2763⟩⟩,⟨⟨Z340,Z3878,Z7833,Z340⟩,⟨Z1383,(R (R Z5286 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z5974,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6929,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4422,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6204,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,Z7131,Z3105,Z3105⟩⟩,⟨⟨(R Z983 u84 84),Z4650,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),(R Z5603 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),Z6512,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,Z7344,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7490,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z4771 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5646,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z164,Z3729,Z7702,Z164⟩,⟨(R u93 Z1286 93),(R (R Z5197 u84 84) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z5791 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2789,Z6801,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),(R Z4022 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5342 u84 84),Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6022,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩,⟨⟨Z724,(R Z4518 u96 96),Z724,Z724⟩,⟨(R u93 Z1593 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6286,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R Z3233 u64 64),Z7207,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7523,(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),(R (R Z4793 u72 72) u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1854,(R (R Z5682 u39 39) u103 103),Z1854,Z1854⟩,⟨(R (R Z2676 u84 84) u124 124),Z6624,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z3773,Z7733,Z247⟩,⟨Z1333,Z5233,Z1333,Z1333⟩,⟨Z2073,(R (R Z5822 u39 39) u103 103),Z2073,Z2073⟩,⟨(R Z2837 u103 103),Z6842,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u76 Z501 76),Z4229,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1474 29),(R (R Z5372 u84 84) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3005 60),Z7055,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4590 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6390,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7249,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7559,(R u65 Z71 65)⟩,⟨Z1148,(R (R Z4838 u72 72) u96 96),Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R (R (R Z5727 u39 39) u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z6690,Z2734,Z2734⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3829,Z7774,(R (R Z297 u72 72) u78 78)⟩,⟨Z1358,(R Z5261 u96 96),Z1358,Z1358⟩,⟨(R u44 Z2150 44),Z5856,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 Z2874 128),Z6881,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4306 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3050 u124 124),Z7096,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z934,(R (R Z4630 u39 39) u103 103),Z934,Z934⟩,⟨Z1756,Z5576,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,Z7317,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7607,(R u65 Z118 65)⟩,⟨(R u88 Z1184 88),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1957,(R (R Z5761 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2770,Z6735,Z2770,Z2770⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3882,Z7844,(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R (R Z5291 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u44 Z2196 44),Z5986,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u49 Z2913 49),Z6951,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4442,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),Z5442,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7143,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z988,Z4660,Z988,Z988⟩,⟨Z1811,Z5610,Z1811,Z1811⟩,⟨Z2575,Z6520,Z2575,Z2575⟩,⟨Z3393,Z7353,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7495,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),(R Z5657 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2626,Z6580,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z176 76),Z3739,Z7708,(R u76 Z176 76)⟩,⟨(R u93 Z1299 93),(R Z5202 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,Z5796,Z2045,Z2045⟩,⟨Z2805,Z6810,Z2805,Z2805⟩⟩,⟨⟨Z459,(R Z4032 u72 72),Z459,Z459⟩,⟨Z1418,(R Z5350 u84 84),Z1418,Z1418⟩,⟨(R u44 Z2253 44),Z6046,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2989,Z7013,Z2989,Z2989⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4526 u96 96),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5492,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),Z6360,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3244 128),Z7216,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z7535,(R u1 Z42 1)⟩,⟨(R u88 Z1124 88),(R Z4803 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1863,Z5693,Z1863,Z1863⟩,⟨(R (R Z2680 u84 84) u124 124),Z6660,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z258 14),Z3799,Z7739,(R u14 Z258 14)⟩,⟨Z1342,Z5240,Z1342,Z1342⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5827 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩,⟨⟨Z524,(R Z4262 u84 84),Z524,Z524⟩,⟨(R u93 Z1485 93),(R Z5376 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z7060,Z3018,Z3018⟩⟩,⟨⟨Z894,Z4596,Z894,Z894⟩,⟨Z1733,Z5550,Z1733,Z1733⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,Z7269,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,Z7582,(R u1 Z90 1)⟩,⟨Z1167,(R Z4847 u72 72),Z1167,Z1167⟩,⟨Z1936,(R Z5732 u96 96),Z1936,Z1936⟩,⟨Z2748,Z6717,Z2748,Z2748⟩⟩,⟨⟨Z305,Z3861,Z7789,Z305⟩,⟨Z1368,(R (R Z5269 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨Z2878,Z6899,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4338 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6172,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7105,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z955,(R (R Z4635 u39 39) u103 103),Z955,Z955⟩,⟨Z1760,(R (R Z5590 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z7323,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7619,(R u65 Z128 65)⟩,⟨Z1200,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1200,Z1200⟩,⟨Z1964,(R (R Z5766 u39 39) u103 103),Z1964,Z1964⟩,⟨Z2775,Z6746,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3923,Z354,Z354⟩,⟨Z1394,Z5309,Z1394,Z1394⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6963,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4450,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5459 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6238,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),Z7160,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z997,Z4686,Z997,Z997⟩,⟨Z1815,Z5616,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6534,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7512,(R u65 Z28 65)⟩,⟨Z1091,(R (R Z4785 u72 72) u84 84),Z1091,Z1091⟩,⟨(R u44 Z1836 44),(R (R Z5664 u39 39) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2645 60),Z6592,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z7719,(R u1 Z195 1)⟩,⟨Z1317,Z5213,Z1317,Z1317⟩,⟨Z2050,Z5801,Z2050,Z2050⟩,⟨(R Z2812 u39 39),Z6829,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u14 Z477 14),Z4194,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u60 Z1426 60),(R Z5356 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6068,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z2994 u124 124),Z7025,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4553,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5515,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6370,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3263,Z7238,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z7541,(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1868 u108 108),(R Z5710 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2694 49),Z6668,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3816,Z7754,(R u14 Z265 14)⟩,⟨Z1348,(R Z5247 u96 96),Z1348,Z1348⟩,⟨(R u109 Z2115 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6859,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z531,(R Z4280 u84 84),Z531,Z531⟩,⟨(R u93 Z1489 93),(R Z5381 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z7084,Z3042,Z3042⟩⟩,⟨⟨Z908,Z4604,Z908,Z908⟩,⟨Z1737,(R (R Z5559 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6414,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,Z7285,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7588,(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1942,(R Z5746 u96 96),Z1942,Z1942⟩,⟨Z2755,Z6722,Z2755,Z2755⟩⟩,⟨⟨Z317,Z3874,Z7805,Z317⟩,⟨Z1378,Z5280,Z1378,Z1378⟩,⟨Z2182,Z5962,Z2182,Z2182⟩,⟨(R u88 Z2882 88),Z6918,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z557,Z4362,Z557,Z557⟩,⟨(R u29 Z1505 29),(R Z5399 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u60 Z3067 60),Z7122,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z960,(R (R Z4644 u39 39) u103 103),Z960,Z960⟩,⟨Z1765,Z5597,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,Z7328,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z7688,Z141⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R (R Z4881 u39 39) u72 72) u103 103),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨Z2779,Z6773,Z2779,Z2779⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4006 u72 72) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1404,(R (R Z5316 u84 84) u96 96),Z1404,Z1404⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨Z2946,Z6984,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4482 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5471,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6254,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3195 128),Z7174,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1004,Z4694,Z1004,Z1004⟩,⟨(R u44 Z1820 44),(R (R Z5625 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2590 49),Z6546,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3422,Z7371,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33810 ok33810)
