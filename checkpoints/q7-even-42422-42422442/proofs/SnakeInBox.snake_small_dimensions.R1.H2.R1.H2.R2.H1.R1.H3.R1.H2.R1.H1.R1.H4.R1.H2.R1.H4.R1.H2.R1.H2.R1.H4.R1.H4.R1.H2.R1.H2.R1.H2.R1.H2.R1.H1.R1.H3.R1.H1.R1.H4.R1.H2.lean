import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27890 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 131952335323248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 1130511268005314572) (lf 1958031) (lf 1958031)) (node (lf 141303419347121) (lf 9003056020057410568204) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83572078723204) (lf 107214463991860) (lf 83572078723204) (lf 83572078723204)) (node (lf 6936804533563976614036) (lf 1144008871808499756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622395033) (lf 1130537656955863062) (lf 123709622395033) (lf 123709622395033)) (node (lf 1007731) (lf 8560262110191096102934) (lf 1007731) (lf 1007731))) (node (node (lf 6641530511650192507012) (lf 131951865561200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559221) (lf 9372080995515052818484) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 891820486613844036) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 9076843020541638803512) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 963864888726962220) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 1135030265090900044) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 7969633025762309292040) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 1089541) (lf 15033720988) (lf 1089541) (lf 1089541)) (node (lf 8781442908838841073806) (lf 1835200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 698139315632504846) (lf 1728595) (lf 1728595)) (node (lf 7852679253) (lf 8560117990604973473806) (lf 7852679253) (lf 7852679253))) (node (node (lf 112710479093899) (lf 117660831973462) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107859607) (lf 123158188638254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1130500274633703462) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 9003074047650059616292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782161559) (lf 105564794454062) (lf 118209782161559) (lf 118209782161559)) (node (lf 1040447) (lf 1135030263614505014) (lf 1040447) (lf 1040447)) (node (lf 7852564517) (lf 1130522267014070342) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 9076843027138708570180) (lf 3260711) (lf 3260711))) (node (node (lf 819750800901554310) (lf 1135007172125491254) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098123517960) (lf 1144052858850623612) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104127590605) (lf 1153018270757289992) (lf 139104127590605) (lf 139104127590605)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 13422362659) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685166) (lf 1835092) (lf 131954281685166) (lf 131954281685166)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 9076770939857856561166) (lf 8523800663) (lf 8523800663))) (node (node (lf 95667109314694) (lf 112155823800387) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107974297) (lf 864791196093300788) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 828759098861748272) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002305) (lf 9002893910262034235440) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 119307280490633) (lf 1144024266716463176) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 15033958484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1130538760896692312) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 8707908156658962727000) (lf 3424567) (lf 3424567))) (node (node (lf 59926403964965) (lf 1144026466008154188) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 1130500272620437512) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192058031) (lf 1153040260990173192) (lf 132507192058031) (lf 132507192058031)) (lf 3359091))) (node (node (node (lf 4765048839) (lf 878297596391964716) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 9371729710346070769708) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 140747891441684) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 8560117993903508357140) (lf 7986913385) (lf 7986913385))) (node (node (lf 14161191059) (lf 1135024762163740739) (lf 14161191059) (lf 14161191059)) (node (lf 1548443) (lf 9298059832039456702516) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 1107982275759226928) (lf 17248821471) (lf 17248821471)) (node (lf 3195139) (lf 9076861030542101807152) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1144052854018785404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 1080973869248577608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 1153052362329145452) (lf 3260743) (lf 3260743))) (node (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285601153036) (lf 1130537656016338952) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662138928) (lf 8707655913298387664908) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 94568940011564) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 138550545711156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770662473870) (lf 1130522263121756172) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248952497) (lf 9076473702282449567758) (lf 17248952497) (lf 17248952497))) (node (node (lf 109961364447366) (lf 1144021519816441908) (lf 109961364447366) (lf 109961364447366)) (node (lf 9002857884217955877012) (lf 9372026947921477763116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 1130504672546062372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056427) (lf 9076861016248450646038) (lf 2056427) (lf 2056427))) (node (node (lf 810733704834072708) (lf 1245268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 123158188703798) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1044942876092203076) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1153056756886061112) (lf 3408159) (lf 3408159))) (node (node (lf 1026919682161262724) (lf 900815593455288366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 1080981565829988436) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 9002650693891923230728) (lf 62129722466349) (lf 62129722466349)) (lf 3277145))) (node (node (node (lf 4630585349) (lf 138548935098435) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 1089988771729391762) (lf 792718756098211854) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852433461) (lf 7305793436785970806798) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552966797) (lf 138551351017539) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 9298059828740921819182) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 1130512369261789222) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 7969876236634862157862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963853893275631750) (lf 1144009973065302062) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819292335) (lf 109964048367688) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 1153055658179723332) (lf 3391789) (lf 3391789))) (node (node (lf 1400875) (lf 117660630351958) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1130480481410842632) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178861))) (node (node (node (lf 13221798021) (lf 1597524) (lf 13221798021) (lf 13221798021)) (node (lf 3557187603) (lf 15034138710) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1130493676355878932) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 9076842997451894620174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122889) (lf 1135019267223158860) (lf 122889) (lf 122889)) (node (lf 101717040857240) (lf 9297978767246163886132) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 891809493645049904) (lf 16980353181) (lf 16980353181)) (node (lf 141304224686305) (lf 8707755012281399296048) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 972861642219094152) (lf 1144026465739718732) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 1080981571198910550) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1130533264412213352) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 9076861052532334362712) (lf 3391803) (lf 3391803))) (node (node (lf 59926403915789) (lf 1080981568782991446) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1130511267736879112) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718443) (lf 9003074032256896827400) (lf 17114718443) (lf 17114718443)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 918841537910636588) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1130500273559961622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 1153055654958497812) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220629) (lf 139653010448510) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 9371864822732938641460) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 1130511270958104632) (lf 17248821465) (lf 17248821465)) (node (lf 3318163) (lf 1153056756349190192) (lf 3318163) (lf 3318163))) (node (node (lf 6375530511) (lf 1573020) (lf 6375530511) (lf 6375530511)) (node (lf 918844288368394372) (lf 9371909869724328706120) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960349040712) (lf 140754334629998) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424585) (lf 9076897093423981297774) (lf 3424585) (lf 3424585))) (node (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 140754333794312) (lf 15906480325) (lf 15906480325)) (node (lf 16175194349) (lf 8560117989505461846028) (lf 16175194349) (lf 16175194349)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 98966516031540) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 117659958689846) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843401) (lf 1130533258238197772) (lf 1843401) (lf 1843401)) (node (lf 16577896691) (lf 7231916388498450808846) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 123157517459510) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 1008905284254859310) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 1130531060825522212) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 7305703376888051138596) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838659603) (lf 16912679036) (lf 5838659603) (lf 5838659603)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 1153030369411907652) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912193109418018) (lf 123157383184436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964745) (lf 139653010145364) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 9002758780282980319240) (lf 132507057873069) (lf 132507057873069)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 11544059948) (lf 2483200005) (lf 2483200005)) (node (lf 7583703085) (lf 131954818023496) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610133) (lf 891797947900542990) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554908754148) (lf 9002893891570336563214) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 918828892453707914) (lf 918844280247222339) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651925142) (lf 1008918478394589230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 1062940781927301158) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 7305739412282139934768) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963870385950048390) (lf 1080963976328511542) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691389105) (lf 1135017070146060360) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 140750777180230) (lf 15906676901) (lf 15906676901)) (node (lf 3408175) (lf 1153040265150922822) (lf 3408175) (lf 3408175))) (node (node (lf 11745468587) (lf 963880281889751112) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 1130484879457419272) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007367613317292) (lf 8560181037701221892104) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211631))) (node (node (node (lf 1543577607) (lf 1835203) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 16107962480) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415315) (lf 1130504671472320532) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 9076897040647423164430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3288440841) (lf 117653516222531) (lf 3288440841) (lf 3288440841)) (node (lf 499755) (lf 105565196550196) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 1044931880975925296) (lf 15101321431) (lf 15101321431)) (node (lf 1157564759124345056) (lf 8560262124484747264048) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1286299) (lf 138548666662996) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 1135039060378615920) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 9003074085033454960744) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307651596) (lf 139653010391166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1130522262853320712) (lf 1663115) (lf 1663115)) (node (lf 9372026984762366017710) (lf 9076897037348888281096) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 1135014320024813612) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 1080969475228827692) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 891797948437413910) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852466233) (lf 9002803823975835500566) (lf 7852466233) (lf 7852466233))) (node (node (lf 1243039680132456452) (lf 1144046257687216240) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2056371) (lf 1135006070466052148) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1130531062167699512) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 9076680890955053170744) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 14362574934) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 963882476215369804) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 140754334695542) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)) (node (node (lf 8707709976289488486540) (lf 109962840309806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1130485979237498892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 7969876222341210996748) (lf 132507192074417) (lf 132507192074417)) (lf 1335448)))) (node (node (node (node (lf 1597579) (lf 112160655638595) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 139650191573046) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174915785) (lf 1130537656284774412) (lf 16174915785) (lf 16174915785)) (node (lf 16577880243) (lf 9002803819577788989454) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 12886237268) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 1008906383766503470) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 1130537657895387172) (lf 1827037) (lf 1827037)) (node (lf 141304224719069) (lf 8781442902787499622436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100615582834835) (lf 123156846280748) (lf 100615582834835) (lf 100615582834835)) (node (lf 516151) (lf 123157516812342) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 9076770969544670511172) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360903) (lf 918834390011314230) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1144037465016746070) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 7969786148149640167432) (lf 132507057823917) (lf 132507057823917)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607919) (lf 15034056780) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632852) (lf 1044920335231418382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138554908639412) (lf 1153030365788028942) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 122891) (lf 1080973874818842696) (lf 122891) (lf 122891)) (node (lf 1515577) (lf 1144009971320127534) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1130537658029604902) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 7305793455477668479024) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715094462601) (lf 15033958552) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197728433) (lf 123158994092108) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 1062968269717995608) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391797) (lf 1153049061244076102) (lf 3391797) (lf 3391797))) (node (node (lf 15772016811) (lf 963882480913006668) (lf 15772016811) (lf 15772016811)) (node (lf 15638012101) (lf 1130493675550572552) (lf 15638012101) (lf 15638012101)) (node (lf 13503521126143666995246) (lf 8560262102494514708488) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375473))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 139654889193596) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1062934734143586324) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 9002803822876323872788) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1543675923) (lf 138546787287107) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751533025017898) (lf 1135012671294242868) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587351) (lf 1071953478740197424) (lf 17114587351) (lf 17114587351)) (node (lf 1157564758318907584) (lf 9003056039848619868208) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 846763051944411276) (lf 138553498730620) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 7896125307828606435400) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 9076897090125446414440) (lf 3293509) (lf 3293509))) (node (node (lf 130304007577771) (lf 12886310956) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 8559955859918876213260) (lf 62129856913457) (lf 62129856913457)) (lf 3473789))) (node (node (node (lf 4899020805) (lf 123156980588590) (lf 4899020805) (lf 4899020805)) (node (lf 134702591025317) (lf 9371864818334892130348) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854937160) (lf 1130531059885998102) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1693418338862694456) (lf 7305793441184017317910) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 86321931657349) (lf 100066028355638) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150015983770) (lf 1135030263480287284) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 1130537659237564472) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8560262128882793775160) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 17046929534) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1144026463994544204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 9002641686692668473352) (lf 7449976939) (lf 7449976939)) (lf 3424597)) (node (node (lf 26941189316623) (lf 139649654702126) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827015) (lf 1130494775330652172) (lf 1827015) (lf 1827015)) (node (lf 141303419347177) (lf 1153030365653811212) (lf 141303419347177) (lf 141303419347177)) (lf 12886147139))))) (node (node (node (node (node (lf 1106053) (lf 138548666662947) (lf 1106053) (lf 1106053)) (node (lf 91276186993368266130636814) (lf 12080283700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040681671) (lf 891797947766325260) (lf 16040681671) (lf 16040681671)) (node (lf 16175177905) (lf 9003074034455920082956) (lf 16175177905) (lf 16175177905))) (node (node (lf 900803497552822404) (lf 963877534721294388) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857885867424759972) (lf 1080987067414872108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 1107970730551590934) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072827) (lf 9076770944255903072278) (lf 2072827) (lf 2072827))) (node (node (lf 702645114753925252) (lf 12215058486) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559213) (lf 900825490804768822) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 9003074058645175894072) (lf 3293461) (lf 3293461))) (node (node (lf 810742502000967812) (lf 123156846313516) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777927) (lf 1144037464345657420) (lf 15503777927) (lf 15503777927)) (node (lf 62129722662989) (lf 8559928836122088685576) (lf 62129722662989) (lf 62129722662989)) (lf 3490135))) (node (node (node (lf 872488965) (lf 131952335356016) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651726) (lf 16107700336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 698140415144149006) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8707691943194918322190) (lf 8389566549) (lf 8389566549))) (node (node (lf 95118293049477) (lf 15033958563) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 1080969475363045422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 9076861023945032040484) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782145171) (lf 95667712852014) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 1144037462869262390) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 1153049061109858372) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 1144014371380248630) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 9372081028500401651824) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 7305793433487435923464) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 13423108168) (lf 13221601413) (lf 13221601413)) (node (lf 131954281685164) (lf 16107044948) (lf 131954281685164) (lf 131954281685164)) (node (lf 65426915254343) (lf 1130537656418992142) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800631) (lf 1153040261392826382) (lf 8523800631) (lf 8523800631))) (node (node (lf 1006739465) (lf 963882476215304259) (lf 1006739465) (lf 1006739465)) (node (lf 106115288719513) (lf 819754093865517108) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304989) (lf 1130504673351368752) (lf 15101304989) (lf 15101304989)) (node (lf 141304358904033) (lf 1153029268558086192) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 119309428007061) (lf 112160387268684) (lf 119309428007061) (lf 119309428007061)) (node (lf 1153027620231151792) (lf 131954281152596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927751) (lf 140751985139800) (lf 7449927751) (lf 7449927751)) (node (lf 3522871) (lf 9003056061838852423768) (lf 3522871) (lf 3522871))) (node (node (lf 26941055082509) (lf 15033663572) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 828747552714588168) (lf 15638143177) (lf 15638143177)) (node (lf 17114734831) (lf 8707908112678497615880) (lf 17114734831) (lf 17114734831)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 864790096044785708) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 140754333892628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913369) (lf 8560181044298291658772) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161207443) (lf 1144031961552699459) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 9371846808334429126708) (lf 2056381) (lf 2056381)) (node (lf 15101305049) (lf 1130538758212337712) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 1153051258790969392) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 11544002604) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 1135017065582329928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161895) (lf 140754334613612) (lf 7584161895) (lf 7584161895)) (node (lf 3293511) (lf 9076897092324469669996) (lf 3293511) (lf 3293511))) (node (node (lf 130304007577765) (lf 15033794604) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601103884) (lf 1107970729612066824) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657386792527921200) (lf 9002803818478277361676) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 94568469520428) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 139650057355316) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679561) (lf 1044920335097200652) (lf 1679561) (lf 1679561)) (node (lf 9445818464107210014896) (lf 6493992582353198022670) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 109961364447364) (lf 105565331415094) (lf 109961364447364) (lf 109961364447364)) (node (lf 9002857885867424645268) (lf 9372080991117006307372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866572952) (lf 882795697320525860) (lf 123159866572952) (lf 123159866572952)) (node (lf 2072701) (lf 6494001601647080685604) (lf 2072701) (lf 2072701))) (node (node (lf 810733705035423876) (lf 14362542166) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685058205) (lf 1135012671428460598) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 1044942873944719428) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 7969885260326791331908) (lf 3440927) (lf 3440927))) (node (node (lf 8412526040113556504708) (lf 963865988238589998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1135024762163740756) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 6493929528659879837704) (lf 68726792233005) (lf 68726792233005)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 138551552606332) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 13422461000) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 882790748645785614) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 7969876223440722624526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907278172292) (lf 139650862964862) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968320663) (lf 9371846805035894243374) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 8560172046994641551398) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963870386017198226) (lf 123157383151668) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325175) (lf 963880284305670216) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (node (lf 3440941) (lf 8560262136579375169606) (lf 3440941) (lf 3440941))) (node (node (lf 3154485291) (lf 15033958556) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 698136016694919176) (lf 14564270279) (lf 14564270279)) (node (lf 8855504637150434525356) (lf 9002893888271801679880) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 1835043) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 9003074035555431710734) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3288457225) (lf 1135019264605519939) (lf 3288457225) (lf 3288457225)) (node (lf 105565532881048) (lf 9371765743541136310324) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523604055) (lf 1130512369932877872) (lf 8523604055) (lf 8523604055)) (node (lf 141304224686273) (lf 9002902917461288992816) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 972878684850667668) (lf 117657945423956) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 131956429291632) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 9076897081329353392216) (lf 3506491) (lf 3506491))) (node (node (lf 90671650296583557193433100) (lf 1144031963566293078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262138234951729288) (lf 891797947497889800) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718439) (lf 9076861008551869251592) (lf 17114718439) (lf 17114718439)) (lf 3539321))) (node (node (node (lf 10134610055) (lf 94568939421740) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025196665124454420) (lf 1008906383632285740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 1130504671606538262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 6493992586751244533782) (lf 7986683961) (lf 7986683961))) (node (node (lf 1243022085866012676) (lf 1135039058432458864) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2056383) (lf 963869282075836468) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 1130512370469748792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326211) (lf 7305793459875714990136) (lf 3326211) (lf 3326211))) (node (node (lf 1288081174635397134) (lf 13423050824) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8412634141899923931268) (lf 9298239987019668127816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 1130538762775740532) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 1153056760509939822) (lf 3375437) (lf 3375437))) (node (node (lf 6936768500368374268044) (lf 98967723868206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758931085) (lf 698136016963354636) (lf 13758931085) (lf 13758931085)) (node (lf 132507192107185) (lf 8707691942095406694412) (lf 132507192107185) (lf 132507192107185)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 12886179907) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 15033876534) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974473) (lf 1071941932861472780) (lf 1974473) (lf 1974473)) (node (lf 16443662547) (lf 7969786151448175050766) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 1080963977066709046) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 9297969756748374245422) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 1062939682415673380) (lf 778315) (lf 778315)) (node (lf 14020088513050138345532) (lf 7969786163542802956324) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838659591) (lf 17046896766) (lf 5838659591) (lf 5838659591)) (node (lf 16980091037) (lf 9371846809433940754486) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1071964473856475204) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 8560262135479863541828) (lf 3195173) (lf 3195173))) (node (node (lf 10847144907794593103878) (lf 1135006072613863476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 1135039055815114836) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 6789194527430081380360) (lf 139104127639757) (lf 139104127639757)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 13087637548) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862660497452) (lf 138551887888456) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 64327135043605) (lf 1130512367651176462) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 7969885230639977381902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7527046286980775231620) (lf 918844288233209928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076626847213796245654) (lf 9298077843139431333934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 1130533259983028262) (lf 1663131) (lf 1663131)) (node (lf 141304358887647) (lf 7969822198936891752496) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 84122774184073) (lf 1135007171857055798) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744825) (lf 1144024269400817736) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 140754334302278) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 8707908146763358076998) (lf 3457327) (lf 3457327))) (node (node (lf 11611234443) (lf 1135017067730141256) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 698140414741495816) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 8707754990291166740488) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 16913268860) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 1130512368053829652) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1153056754067488782) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 401421) (lf 117660831105108) (lf 401421) (lf 401421)) (node (lf 516147) (lf 963875885453852724) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 1130531061630828592) (lf 1843423) (lf 1843423)) (node (lf 1157564759124345024) (lf 8707836077074692112432) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1269907) (lf 139648178307156) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1144046259633373296) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 140753058881640) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9076861061328427384936) (lf 3178821) (lf 3178821))) (node (node (lf 90673421238059478307602444) (lf 1135039057962696816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1044920334828765192) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1153056753664835592) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 819750794189783086) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 1135012670757371948) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 1130512368188047382) (lf 5973401685) (lf 5973401685)) (node (lf 7047159865) (lf 9076590800270807924758) (lf 7047159865) (lf 7047159865))) (node (node (lf 86321931657363) (lf 1144046255204073539) (lf 86321931657363) (lf 86321931657363)) (node (lf 1400987) (lf 1144013269855010868) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 1062950677531951160) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 7969885253729721565240) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 1835164) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 123158993207372) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108541542600) (lf 5239505895649074839560) (lf 128108541542600) (lf 128108541542600)) (lf 3490125)) (node (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663175) (lf 738675560435449868) (lf 1663175) (lf 1663175)) (node (lf 17248952559) (lf 8560172032700990390284) (lf 17248952559) (lf 17248952559)) (lf 1597592)))) (node (node (node (node (lf 1335443) (lf 10469670979) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 13423345736) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079629) (lf 1130538755796418572) (lf 16175079629) (lf 16175079629)) (node (lf 16309182643) (lf 9076590795872761413646) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217674763) (lf 12885590083) (lf 42334217674763) (lf 42334217674763)) (node (lf 101717107957927) (lf 8855256906177794457646) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 9002803831672416895012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118207768879251) (lf 1080958478770372652) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341879) (lf 1135007169977679926) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 140750642962500) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1153040265016705092) (lf 3326245) (lf 3326245))) (node (node (lf 127005875364007) (lf 100066027798582) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9372026971011221946454) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 8560081958509419560968) (lf 139104396091597) (lf 139104396091597)) (lf 3162467))) (node (node (node (lf 11074084997) (lf 12215148598) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 131955086458956) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974708232082422267924) (lf 1130531059349127182) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 8560262105793049591822) (lf 2023543) (lf 2023543))) (node (node (lf 385039) (lf 1135017065582231619) (lf 385039) (lf 385039)) (node (lf 3825655861) (lf 1135030263077634094) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 7969876242132420296752) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119307280507017) (lf 131954281480304) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197695665) (lf 1080976073640771660) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 1130533263338471512) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 9076861042636729712710) (lf 3424565) (lf 3424565))) (node (node (lf 8633859947400709554314) (lf 123158993797196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495625) (lf 747682759421771784) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538450182190) (lf 8707836055084459556872) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3408241))) (node (node (node (lf 4764852231) (lf 17046986878) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 6641611587432091074604) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415255) (lf 1130533258775068692) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 7231952420594004721684) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10109185075051545919507) (lf 139646433132611) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1564861) (lf 1144019870549000244) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 1130534360165761072) (lf 2089183) (lf 2089183)) (node (lf 1157563658807279808) (lf 9076843016143592292400) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 990878240020267148) (lf 139653010358398) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 1099008061853302892) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 1153055660595642472) (lf 3342661) (lf 3342661))) (node (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 1071941932593037320) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722695729) (lf 6493992581253686394892) (lf 62129722695729) (lf 62129722695729)) (lf 3506557))) (node (node (node (lf 1188989884648439812) (lf 105565197197364) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702591025301) (lf 123156845723692) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 1062934734277804054) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693417238545760312) (lf 7969885235038023893014) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 99516339658901) (lf 12886179992) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 1144037462735044660) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130538758749208632) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 9002983986652628320312) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 810742501396086828) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 8855401037858544992332) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 6493893499862860808200) (lf 16040960235) (lf 16040960235)) (lf 3473749)) (node (node (lf 61026184060967) (lf 100067638165556) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958087) (lf 792718755963994124) (lf 1958087) (lf 1958087)) (node (lf 16175177961) (lf 8560262104693537964044) (lf 16175177961) (lf 16175177961)) (lf 13087801496))))) (node (node (node (node (node (lf 1138821) (lf 1335452) (lf 1138821) (lf 1138821)) (node (lf 91277957880799342247591950) (lf 15033860148) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040681615) (lf 1130512367516958732) (lf 16040681615) (lf 16040681615)) (node (lf 17248952553) (lf 9076861010750892507148) (lf 17248952553) (lf 17248952553))) (node (node (lf 109960357789828) (lf 123157383241780) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759956) (lf 1135030262943416364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 140754333909014) (lf 123159866687640) (lf 123159866687640)) (node (lf 2089211) (lf 8707908120375079010326) (lf 2089211) (lf 2089211))) (node (node (lf 810733705035423890) (lf 13423018056) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953559197) (lf 918839889314283574) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 972885282054144068) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 9076861034940148318264) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682631049378) (lf 1080958479038808108) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 9372026965513663807564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930637) (lf 8707502788712033533960) (lf 68727060930637) (lf 68727060930637)) (lf 3178841))) (node (node (node (lf 1409359877) (lf 131951865233475) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715618958) (lf 16913006716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 9002839848374808018958) (lf 8389566517) (lf 8389566517))) (node (node (lf 112710479093893) (lf 131954281570416) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 1144019870146347054) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 882796796832153638) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9002803832771928522790) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145159) (lf 123156980498478) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 9372026953419035902006) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 9076861041537218084932) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981061849222) (lf 112163072213068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 129752774959212) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127393965) (lf 7969876220142187741192) (lf 139104127393965) (lf 139104127393965)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 140747891392526) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 8707908115977032499214) (lf 7986667575) (lf 7986667575))) (node (node (lf 122893) (lf 1080976071694614604) (lf 122893) (lf 122893)) (node (lf 106115288703129) (lf 7896026217641687826484) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353229) (lf 882802294390292528) (lf 16980353229) (lf 16980353229)) (node (lf 141304358904001) (lf 7969885249331675054128) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 119309428007049) (lf 123158993764428) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231119024) (lf 138551351017556) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927719) (lf 140754334449752) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 9076843038133824847960) (lf 3277113) (lf 3277113))) (node (node (lf 59926672416805) (lf 138548935098452) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270217) (lf 1130504670667014152) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735727) (lf 9003056017858387312648) (lf 140203907735727) (lf 140203907735727)) (lf 3408249))) (node (node (node (lf 10134560903) (lf 819749701120606252) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 810742496564248620) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 1130494776001740822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913337) (lf 8560262109091584475156) (lf 7986913337) (lf 7986913337))) (node (node (lf 14161436819) (lf 131956429054064) (lf 14161436819) (lf 14161436819)) (node (lf 1564851) (lf 918833285667848244) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 140749300785200) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260675) (lf 1153052358302613552) (lf 3260675) (lf 3260675))) (node (node (lf 778255) (lf 12080873524) (lf 778255) (lf 778255)) (node (lf 97926681115943859833552900) (lf 1144024264971288648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161893) (lf 1130537662861443182) (lf 7584161893) (lf 7584161893)) (node (lf 3342663) (lf 1153055660864077932) (lf 3342663) (lf 3342663))) (node (node (lf 103915728511117) (lf 131952938975276) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980237) (lf 1130538755527983112) (lf 13758980237) (lf 13758980237)) (node (lf 132507192107241) (lf 9076590794773249785868) (lf 132507192107241) (lf 132507192107241)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 107213927710764) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 109963377180726) (lf 97318524510351) (lf 97318524510351)) (node (lf 1843405) (lf 1130531059214909452) (lf 1843405) (lf 1843405)) (node (lf 7986913395) (lf 8707610878401625505806) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 900819991971561526) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 864790096179003438) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 1130512369127571492) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 6789194542823244169252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 1835160) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1144019870683217974) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 8560181070686570725444) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 123156980531246) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 131956428636244) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016382146554406048989228) (lf 8707538817509052563464) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 139648916750462) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688749) (lf 117661166649416) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 882783600545136654) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 8560172033800502018062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918820095354028164) (lf 139650862661699) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010591510958326464662) (lf 918829987132964910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 1044926383417786406) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 9076861025044543668262) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026202252887867526) (lf 1080962876816883764) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325167) (lf 123158725656648) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 8707836089169320017990) (lf 3457325) (lf 3457325))) (node (node (lf 7181017131) (lf 131954281513072) (lf 7181017131) (lf 7181017131)) (node (lf 15638012103) (lf 1130481580922486792) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007368015970476) (lf 1153029265873731592) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309933))) (node (node (node (lf 1105927) (lf 1835171) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 792718756500865044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 9076861011850404134926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 401423) (lf 1135019269370642508) (lf 401423) (lf 401423)) (node (lf 516157) (lf 900825490670551092) (lf 516157) (lf 516157)) (node (lf 778327) (lf 972874286937866288) (lf 778327) (lf 778327)) (node (lf 141304224555201) (lf 9076689893756261417008) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972878684850667656) (lf 15033630804) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 138553499058300) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1130537662458789992) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 1153055659521900632) (lf 3522875) (lf 3522875))) (node (node (lf 90673421238059478307651620) (lf 131956428996720) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1153051256106614792) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 1080971124496269356) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 105564659679276) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 882790749182656534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 7305703369191469744150) (lf 7852597337) (lf 7852597337))) (node (node (lf 1243039678052057092) (lf 1135039055815114819) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466539) (lf 123157382594612) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1130522266074546232) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 7969876246530466807864) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 13691486284) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 9372026963314640552008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 140753864188020) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391821) (lf 1153056760912593012) (lf 3391821) (lf 3391821))) (node (node (lf 8707709976289488486564) (lf 100067235512366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480269) (lf 698139315498287116) (lf 15906480269) (lf 15906480269)) (node (lf 141303419363561) (lf 9002839847275296391180) (lf 141303419363561) (lf 141303419363561)) (lf 10470228035)))) (node (node (node (node (lf 1204363) (lf 13087801500) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 131953610063926) (lf 131403519221903) (lf 131403519221903)) (node (lf 1974497) (lf 1130534357749841932) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 8707655914397899292686) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 109964048269379) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 9371756733043346669614) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 1130533259848810532) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 8560081973902582349860) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 105564660236332) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 918834385179476022) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1130534361507938372) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707836088069808390212) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912192639614982) (lf 105565331357750) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 1144046255204073556) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639725) (lf 7231916385199915925512) (lf 139104127639725) (lf 139104127639725)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 11678277678) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 139651399532616) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 972862741193359374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 138554908754100) (lf 8560181040999756775438) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 918828892453707908) (lf 109956800512067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651826838) (lf 123156979941422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 1071947981182058534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 8560118009296671146032) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462613) (lf 112163072180300) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744817) (lf 112163071623244) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 1044953871208480856) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 9003056051943247773766) (lf 3178801) (lf 3178801))) (node (node (lf 15772000427) (lf 1144024266984898632) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130485978969063432) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574827) (lf 9002902895471056437256) (lf 69826572574827) (lf 69826572574827)) (lf 3309935))) (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 17047486590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 1130522263658627092) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365782) (lf 6493992585651732906004) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 401417) (lf 15033983060) (lf 401417) (lf 401417)) (node (lf 516139) (lf 123158188687412) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 1062946279485440048) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124213952) (lf 9002983982254581809200) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1269899) (lf 123159664853078) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1144052856703139964) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 140754334580840) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 1153051262549065832) (lf 3195205) (lf 3195205))) (node (node (lf 97318390292645) (lf 95669054717996) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 1130531058946473992) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 8559928838321111941132) (lf 62129856946281) (lf 62129856946281)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 105564794544174) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447573) (lf 918828887621337132) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 1130522263792844822) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 7305739397988488773654) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 99516071190675) (lf 1144052852273938499) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056363) (lf 9371909858729212428340) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1130533261190987832) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 16107405424) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1080976068271833164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582792) (lf 8559919828922833928200) (lf 131957033582792) (lf 131957033582792)) (lf 3375445)) (node (node (lf 8707709976289488437388) (lf 15033810990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1958091) (lf 1130493675819008012) (lf 1958091) (lf 1958091)) (node (lf 141303419363505) (lf 7969885229540465754124) (lf 141303419363505) (lf 141303419363505)) (lf 12886147107)))) (node (node (node (node (lf 1597587) (lf 13087506516) (lf 1597587) (lf 1597587)) (node (lf 7010555477762724118670) (lf 1572948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079625) (lf 140747891376140) (lf 16175079625) (lf 16175079625)) (node (lf 9224480056519836713138) (lf 7305739393590442262542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167751181) (lf 13087801428) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669491) (lf 918839888777412654) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810635) (lf 140754334023716) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 9076590807967389319204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615582834823) (lf 1135001674298916908) (lf 100615582834823) (lf 100615582834823)) (node (lf 516143) (lf 1008923976489680950) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 140754334285892) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 8707908145663846449220) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427527) (lf 963870386285101110) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098123534404) (lf 1135039062526099568) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 139104396091565) (lf 8707655911099364409352) (lf 139104396091565) (lf 139104396091565)) (lf 3195235))) (node (node (node (lf 13221568645) (lf 1573027) (lf 13221568645) (lf 13221568645)) (node (lf 131953275027628) (lf 138552156323916) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974726246480931749908) (lf 1062934733740933134) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800691) (lf 8707836058382994440206) (lf 8523800691) (lf 8523800691))) (node (node (lf 11745222795) (lf 1135017070347386952) (lf 11745222795) (lf 11745222795)) (node (lf 171527639580724) (lf 1144037462332391470) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389369933) (lf 140748629696550) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002353) (lf 8560172052492199690288) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 119309428007063) (lf 138551351246972) (lf 119309428007063) (lf 119309428007063)) (node (lf 869299194305118384) (lf 1135019269169315916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 1130534362850115672) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 1153051260267364422) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 1080976071224852556) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1130494775062216712) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 9002983960264349253640) (lf 16175194347) (lf 16175194347)) (lf 3457393))) (node (node (node (lf 2617434119) (lf 783720904101576748) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 864786797509853228) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1130534358286712852) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050110474928310) (lf 7305739396888977145876) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10134659219) (lf 139651063988308) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 900818887158333492) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 1098975076504469552) (lf 15101321433) (lf 15101321433)) (node (lf 3162371) (lf 1153049059767681072) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 1135039057694261360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115943860034904130) (lf 9298077857433082495048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 1130537662727225452) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 1153056760107286632) (lf 3162439) (lf 3162439))) (node (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 1130534357481406472) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577312605488510992432) (lf 6789194529629104635916) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 105565196410932) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915996881045) (lf 1080958476085788716) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 1130533258909286422) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 8560181045397803286550) (lf 1024123) (lf 1024123))) (node (node (lf 99516071190661) (lf 112160656261196) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 9298239976024551850036) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 140754334187576) (lf 1990887) (lf 1990887)) (node (lf 3522835) (lf 9076770962947600744504) (lf 3522835) (lf 3522835))) (node (node (lf 10773348923200854310916) (lf 900814493943660588) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 9371909871923351961676) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 7231763262812585050120) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 61026184060943) (lf 12886376500) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630351) (lf 1130500272888872972) (lf 1630351) (lf 1630351)) (node (lf 132507057856689) (lf 8707836057283482812428) (lf 132507057856689) (lf 132507057856689)) (lf 112160387203139))))) (node (node (node (node (node (lf 1204357) (lf 1597596) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 131953475846196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 972862741059141644) (lf 16040648847) (lf 16040648847)) (node (lf 16175145137) (lf 9076897039547911536652) (lf 16175145137) (lf 16175145137))) (node (node (lf 900803497552822404) (lf 1080962877555081268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 1144037462198173740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 792723704772952100) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056435) (lf 9076843001849941131286) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 13691453516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980123837) (lf 105565330767926) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1130522266879852612) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 9076897063737167347768) (lf 3359007) (lf 3359007))) (node (node (lf 1026915284114751620) (lf 1144008873822109740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 8781289765007005958152) (lf 68727060930605) (lf 68727060930605)) (lf 3211609))) (node (node (node (lf 2483101701) (lf 138549405122684) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 17047224446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1130494775464869902) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 9076626824669780443150) (lf 7852564565) (lf 7852564565))) (node (node (lf 112711552835717) (lf 131954281152579) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418983) (lf 7896107279136445759534) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1130511269750145062) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529086) (lf 9076590809066900946982) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 819738705199775878) (lf 1135002773810544686) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 17114341567) (lf 9372080996614564446262) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 1062958374113345606) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 1153051260133146692) (lf 3375405) (lf 3375405))) (node (node (lf 8486322024707295297670) (lf 12886179924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 698134917183275016) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368016167116) (lf 8560172030501967134728) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 13691805772) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 17046683732) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 140754333843470) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260759) (lf 9003056021156922195982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3288457229) (lf 1080976073842098252) (lf 3288457229) (lf 3288457229)) (node (lf 105565532897460) (lf 1008906384169156660) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 1130511270421233712) (lf 14832738461) (lf 14832738461)) (node (lf 141304358772929) (lf 8560181059691454447664) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 828746454143238280) (lf 1135019266484961356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620096901296) (lf 139650862661716) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798663) (lf 1062977065811017832) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 1153049062452035672) (lf 3359035) (lf 3359035))) (node (node (lf 59926672416781) (lf 139648446742612) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 882790748243132424) (lf 15638012041) (lf 15638012041)) (node (lf 16175194287) (lf 1153049057083326472) (lf 16175194287) (lf 16175194287)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 918828892922937388) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 1008905284120641580) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 792718756635082774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 9076861015148939018260) (lf 7986815065) (lf 7986815065))) (node (node (lf 7748434236364146507923) (lf 131956429316208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 1008918478797242420) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 140754334122032) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 9076897059339120836656) (lf 3293443) (lf 3293443))) (node (node (lf 4228046863) (lf 12215091254) (lf 4228046863) (lf 4228046863)) (node (lf 1026932878649893058) (lf 8855401035659521736776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161865) (lf 1130538762373087342) (lf 7584161865) (lf 7584161865)) (node (lf 3408201) (lf 1153056760375722092) (lf 3408201) (lf 3408201))) (node (node (lf 130304007577741) (lf 138550008840236) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 140747891343368) (lf 14832738501) (lf 14832738501)) (node (lf 141303419363565) (lf 7969822179145682452492) (lf 141303419363565) (lf 141303419363565)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 95668451639342) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 12214501430) (lf 105015240155303) (lf 105015240155303)) (node (lf 1974477) (lf 1062934733606715404) (lf 1974477) (lf 1974477)) (node (lf 111830139851395719213236274) (lf 6789194530728616263694) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9597722763) (lf 900827140072210486) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 810743596075876398) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 1130522264732368932) (lf 761939) (lf 761939)) (node (lf 14020088513050675347516) (lf 7231916400593078714404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691175955) (lf 16107372656) (lf 3691175955) (lf 3691175955)) (node (lf 12684992669) (lf 7896107283534492270646) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8707755023276515573828) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012479320070) (lf 98966516170804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 138553498501204) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091627) (lf 6493992579054663139336) (lf 139104396091627) (lf 139104396091627)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 139648446742595) (lf 4630618117) (lf 4630618117)) (node (lf 7583703087) (lf 15034024008) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 8707745986390446866446) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828891447050372) (lf 139651064529022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 7896125293534955274286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1130531060959739942) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 9076897053841562697766) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870386017198214) (lf 105565331324982) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1144019871287656622) (lf 1080973874617516104) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 9002983994349209714758) (lf 3359023) (lf 3359023))) (node (node (lf 3154468875) (lf 109961632448584) (lf 3154468875) (lf 3154468875)) (node (lf 13490512009) (lf 698139315229851656) (lf 13490512009) (lf 13490512009)) (node (lf 9298226494919463764140) (lf 7969885227341442498568) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162479))) (node (node (node (lf 1006706695) (lf 1835075) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 1130500273425743892) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323415) (lf 9003083042754686468110) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 106505) (lf 1144026463994478659) (lf 106505) (lf 106505)) (node (lf 499763) (lf 918839889180065844) (lf 499763) (lf 499763)) (node (lf 1040479) (lf 1130522265537675312) (lf 1040479) (lf 1040479)) (node (lf 141303419248833) (lf 1153030368069730352) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 972878684850651272) (lf 131951596798036) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 139653010686078) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1108013062084804712) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1153056759033544792) (lf 3350935) (lf 3350935))) (node (node (lf 90673421184014633310388236) (lf 138553498763388) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 972862740790706184) (lf 1679563) (lf 1679563)) (node (lf 17114718383) (lf 9003083039456151584776) (lf 17114718383) (lf 17114718383)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 1135001672419401772) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 123158188621868) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1130511268676403222) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 7969786155846221561878) (lf 7852597305) (lf 7852597305))) (node (node (lf 10182981059645083369476) (lf 1135039060579942512) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 1080962874132299828) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 1278036) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 9372081006510169096264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957033582820) (lf 140754334679156) (lf 131957033582820) (lf 131957033582820)) (lf 3440973)) (node (node (lf 8707655931444491223180) (lf 12886327342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 698140415009931276) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194345) (lf 7305793435686459179020) (lf 16175194345) (lf 16175194345)) (lf 13087506584)))) (node (node (node (node (lf 1335435) (lf 109961632350275) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101173961) (lf 1098963530625744908) (lf 15101173961) (lf 15101173961)) (node (lf 16577880275) (lf 8781442890692871716878) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 112163071557699) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 7896026214343152943150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844770111562) (lf 1071946881670430756) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304224719085) (lf 8707655926492527198244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10256777044238822162438) (lf 94568201224236) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309039) (lf 1008918478931460150) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 1130537660042870852) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 9002983993249698086980) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952352403462) (lf 900819991501799478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1144052852273938516) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091621) (lf 7305703361494888349704) (lf 139104396091621) (lf 139104396091621)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 13087653934) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 13690896460) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762089264516544363790356) (lf 1130522263255973902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 9002902898769591320590) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1171471) (lf 963880277192015939) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1135002771931168814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130534359494672422) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 9076626843361478115376) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119307280507029) (lf 12886147156) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115557171377) (lf 963882483328925772) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369543845) (lf 1130531064315183192) (lf 15369543845) (lf 15369543845)) (node (lf 3375413) (lf 9076843028238220197958) (lf 3375413) (lf 3375413))) (node (node (lf 11745452171) (lf 112160655704140) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 738675560167014408) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574767) (lf 1153030365385375752) (lf 69826572574767) (lf 69826572574767)) (lf 3342703))) (node (node (node (lf 1543626759) (lf 16912769148) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1130531059751780372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365750) (lf 8707655917696434176020) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1225005487863463944) (lf 131952334995540) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 417835) (lf 1080969475765698612) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 1130533260654116912) (lf 1827031) (lf 1827031)) (node (lf 9482770506746634698944) (lf 9076770958549554233392) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 121506572181645) (lf 131956428963952) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 918844280784126024) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1071986464089030764) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 1153052362060709992) (lf 3260741) (lf 3260741))) (node (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1062934733338279944) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946225) (lf 8707502790911056789516) (lf 62129856946225) (lf 62129856946225)) (lf 3441021))) (node (node (node (lf 1122313) (lf 105564793757742) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 1008918478260371500) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 1044920335768289302) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825528) (lf 8560117995003019984918) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99516339626131) (lf 1278104) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 1080987067951743028) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 1130534360702631992) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 9002902921859335503928) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 16912711804) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1135019264605585484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033566408) (lf 8707493781512778776584) (lf 131957033566408) (lf 131957033566408)) (lf 3391829)) (node (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 1663119) (lf 747682759690207244) (lf 1663119) (lf 1663119)) (node (lf 16175194289) (lf 8560181039900245147660) (lf 16175194289) (lf 16175194289)) (lf 12886237336)))) (node (node (node (node (lf 7158066364012550996100) (lf 117658213859395) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 14362869846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429390024) (lf 140754333827084) (lf 131956429390024) (lf 131956429390024)) (node (lf 2007157) (lf 7969822180245194080270) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 117660629778499) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505339063) (lf 105564793897006) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 792724804284579878) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1153018272636338212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118207768879239) (lf 1144008873553674284) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341871) (lf 8855401025763917086774) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 972886381565771846) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 9003056050843736145988) (lf 3211559) (lf 3211559))) (node (node (lf 127005875298439) (lf 123157517402166) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532526851584983048) (lf 1144046261780856944) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132507057627309) (lf 9002803816279254106120) (lf 132507057627309) (lf 132507057627309)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1597632) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564880044) (lf 14362001492) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400518164) (lf 1071941932995690510) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800679) (lf 9002983963562884136974) (lf 8523800679) (lf 8523800679))) (node (node (lf 11745222791) (lf 1144024264971190339) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 9372080992216517935150) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 140754334040102) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 8707746005082144538672) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 101715094446217) (lf 139650862874750) (lf 101715094446217) (lf 101715094446217)) (node (lf 9445602264933595545776) (lf 1144026468424073292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274567) (lf 1130537661385048152) (lf 7047274567) (lf 7047274567)) (node (lf 3408183) (lf 9076897071433748742214) (lf 3408183) (lf 3408183))) (node (node (lf 24741897609229) (lf 1135019266753396812) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 792718755695558664) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 9076770936559321677832) (lf 16175194343) (lf 16175194343)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 783720897659125804) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 1008901985585709100) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 1130537656821645332) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 7969822183543728963604) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013707411) (lf 1080981569252753494) (lf 12013707411) (lf 12013707411)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 1130537658700693552) (lf 141302345490649) (lf 141302345490649)) (node (lf 3187075) (lf 9003074054247129382960) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 1144046256949018736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 963880277192114248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 1108015261108060268) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 9076870070726705397868) (lf 3211591) (lf 3211591))) (node (node (lf 103915728511141) (lf 11543412780) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 1098963530357309448) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662171696) (lf 7969786150348663422988) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 107215270084660) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702322458773) (lf 1135001672419541036) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 1130534358420930582) (lf 119311441666201) (lf 119311441666201)) (node (lf 1040507) (lf 9002902903167637831702) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626117) (lf 15033663640) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107757) (lf 9372026952319524274228) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 891820488761327684) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 9003056044246666379320) (lf 3178773) (lf 3178773))) (node (node (lf 10773348927598900822020) (lf 918828892453175340) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503909063) (lf 1080987069562355788) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 7305550239107557474312) (lf 15906726059) (lf 15906726059)) (lf 3408215)) (node (node (lf 61026049810471) (lf 109963242962996) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958111) (lf 882790748511567884) (lf 1958111) (lf 1958111)) (node (lf 17248952557) (lf 9002983962463372509196) (lf 17248952557) (lf 17248952557)) (lf 10201235523))))))
set_option maxRecDepth 524288 in
private def p27890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42760fc8192a1371d8c8458192a1331d3c3b28f06a12f0d2c2a3844306ed42560a280889f23000c0098f9083cb07940eb82f8a1273f343af50918006003c847c27b020d423632c865b0aaa1242845c7970e45422628185d0a10f406c3d1508583f6064a841c5a9204f140c318446b8692147c216836287530d4c1d4902688d311a4251846aa1031844299850ca0ff10bc1b1507d89160dec24250298a6640a283dc3511f2141e62a3844906ed1bde3cb86f6a02b04ec80a42b58ab601a41c242b385660b9415a5077806e415283ac5270ae502d60b680b4a0e701a42ab8455070941b60b7906ca0e3142427e8459070941be0038003024d40e60b78193207201ea836c54100ba0652835c16f01b20a3c0ca87b3822e1c84382c7b30e090a2e1e48088850f0a2c16e82869fb3135c1bd84629f9701d47e54639865a3f62097c3b90a5215b2095c12f001e04aa31ac1730082060a2d8c63909ea18d22d6c5b109e616b2834c67d097a0274806858b03a2419e3ec872d8f7e1cb2832c6250c522d12831c57b0ba1418604780aaa0bf1844319505d8c22387e29986329bdb0ca41564de9a0be387a6f3d05d1bce37b46f44e2589e213cc2e84e1f9c3e38843368e24a0bf417c339866f1c7d417e71d86711c8d3e1e103867f1f0d417682e8dff0cde37ea82ec6730ce238026f6c66d1bd9416e36f87a282fb05b401681c902f9416606e8106a0af023c0605055811e02ba829c6850d061b5232ec6110c6d196632c84fd0cb9408616c90210fa10f8e19283e28fd71fac3a6c2d90ea21d32828c2970fca1d063e48740a09f15543578656a09b0d44299836ea097195c32a82ab08c94126152846482bf05440af5047864a1742822c08f0159400e0aa815101593ace7599002836705dc0d9801ea0870a440ca475d864a0cf236fc6df0eba0dd27a5c0110a193c1e2a5837586960dd21b3c35106cd3bf6783866f0cda3bf2783cf070ce63d2a820c34b00c20dda81fc24b05f140f633286631df140ee0ba85590a1940e67c686f288a7038c2298428a06f1f3c37a50358ad2064c819cf8d0f451cd63e68734a0631d743e686f28fbf1f7c3f08774a05f06c410e502d99f2098462f502b8fae1de63e487789eff19f47bf502986a20efc813c03d06d9409628686870c2e12d2811c54d0add40863f087468f8f1f5c33c86ef8dde1f1a80fc34906c14076388901b8f9a1d7280cc2911419405e0b6817c8d1f19f4347501580ca020a346c67d0d19404e33e82fd0d1d184e3438612a02310bc4a646138c2612d205ac2610a2e00c40bf40958362025406040b18162001405a500d85fe162c34946a18d0a0c9c26a86c70d6e155418384c10d4215ec085449189aa40321f1c1b1046a088a1efc3df09220f8a807c4bd0b0a3dfa806c6850d8e402e19386b8a0133f1c3854347898a1a82085c6830d3e1a84308852d0a190416082800702150d160b9803b0a6a09e40c4408b868e0b6c1a240898116000c044500780ca0222802c04706d11b8e1fe84648dc3000437186e087cb024c1f280ae9f5708d47d550039da23ad43358eda9d67400c75986691dad400e33986671d6d400619686ba9fff14a41b34ffd8a2e05f27fdc1751ff51c6e1a9871a9ff70a840d247038e3203ac374c6e90e053fe630383ad0ae93fde22b83849feb05d42a981a29fe7025410b80c09fe31844152865a9fdf094c17c4e4984960aba720c0dd0259389e7f78e491c8219cc7134fef9fde38ec3348e1e9fdf19ac3338e208d771a1435d47458f661d127f5c3511fd53fb61a881730092007a7f5c36f08160db23d7c7cd0f5d3fa61f983f987f2117425a4fe7988230fc25a4fe58a6e01241b547598f2e1d62389c7cf0e253f8e308865a8e3711641d583848ddb037c17c420f8dda1c6a04bc155012d082e107820b05f11e263d987889fc30ff41fd82229fbf0c1c4d941a78d0a069c2ac855d0d753f7606e81269ee3130c7b84fdb87fa33227e2c1511f893f6634284db0b9e1ae27ebc30506853f5635e86c516993f0e18383428f8705447e147018f661c023d5c7c30f553f4e26084c3137d3f4630886309f9f1a0c3504fcd8f9e1d527e5c55f03491df63f0877c8e531f543944fc98efa1f843e847838f321e0a7e3c6ef0f013ee60a88fb89f8b131c7e1c30502bd3f063ac87970e313efe26283f09f7b0c0c7d047878eaa1f3c3c34f73898e3dca7dcc4c91f713eee3aa87cf0f493ee6189815e9f6f189417e86909f6b1ef42ef4fb384d21f7c3f087369f6306c410f457789e2195a2bac57509e215da7d7c5550cad1ef63ef87e10f711bc637887bc9f5b3de43e84fab86060cf27d4c2c51ee93e9e17682269f4b02940af4fa382ee05e417c4fa1836207c27cfc6830622169435147398faa1ce27cec35506ae12d27cdc473084610e27becf7d0bc53e662c381d09f2f092c0d8830905f13e5618580fb02b93e4e12382969f2314cc1b64f8f8e223e363e6871c8f371b7c3cd84ee9f0f3e1c3554f8b823a05327c4c2071f0f1f9c399c7bf0e653e1619683250da53e0e10387b90e5f1f843974f8181ba007a7bfc5df0d263df63dd87d38faa1f4a383c7e10e0d3dee3f4870f8f321c3a7bcc7e10fbd3dde16e82ae9eeb0c0419e4f7382a202a47b8c30f02bd3dbe28184f3062613240ae86a301f618da0aec15102b9) (q (ReplayFast.packedGroup 6 0x451e2a790b4a28b0cac17c45eb83ce17ac11e51438676090a868c05d21a1450680d8f06a27f1844884513d8a3e0d8a89dc2db056d44e601e852906d544de2a78572a26b0c140ae5133806e0212898c42f224517b62f6856ca25f019c042512d8a9e43b2895d09306ed44a60339080a24f0a3c506512580d240e2382c529216d00063828000a247447c28a80330f4a3f341b150fb80b243ea890c5410325447e28a8568a23b155c1c240878272021a845d08b21b1446e8478f06a23314bc1b551178aea43de367808aa1cb137c25a50c78986056a02dc05b21373c1c2a581f9211f1d943928192a103084c83cc559034541a63348e9ca09714942b6503d8abe0e1281cc551070940d62ae904aa01f014c81c500d8cfa403a7fec54120693f5628890f686c30d241b04fb78a86426a7d2c2ff20d1069e0ba81a69edf1a247b74f9985fe3e623f0c351222d1f5603680848f9b018c04047c98286423a2f8c54d0be10a7e2eb829e8f83014c84e47bf86a242023d0c061218d1e7e1a590788f33018487247978cc240f23cac16d1ff91e4e33e900c8d431a8424847918d863f523b9c4c71f491a5633e869482ff05b40bf435d86920d721afc34906bd0d961a48364832f05bc0cb418f82de063a1bbc34b06ed064e0b78192832305bc0c846a78cfe1a9a356c67f0d591aa633f86a88ea319f47db46918cfa1a421bcc34b06f11a4e33e86928d5719fc3554403872a100a06dc75101b51d0e3a887428dfb1e6437e474f8f321dca375c74f0dd51be63a786f88dcf1e5c37347638f2e1d8a3b8c7bf0ee11bee3df86fa8ed31f243b4473b8f921cea372c7d50dc90b663ea82d88edb1f543b6460f8fc2183a3a4c7e10e911cf63f0873c8dbb1f3436e460f8f82183a277c7a109dd1e3e3cf84ee892f1e5424b478d8f1e125a3c5c791092d1d263c584968dfb1e4c24b46e58f1a125a16cc74905b1036e37e80da80031b9400046dd8dba0002373c6e700011bae3758000a1071a5c2969082a183016c860509182864242838c07320e10a2e0a2828a856b0d4c15a50978722425a0bec51d02f9114e1ab84529e0f018478343478d060d1a802c35120093eae1928faaa0171a148054fff86a23ffa7fdc0711ff51c6e039871a9fe701b47f94f7182a23dc27e9c4bf1fa5039e0a980e68c3b1a1c30e41bb82ee06ea35ac6850d691ade34286b68d731a1435c41a382ea068a0acc15102b1056e0a8815a82c305440b0418b82e6062a0c4c173031106160b98184830f05cc0c341a182ea06821b4c35106d10dbe1a8836e8d3f1a0c34f469d8d061a7234dc6830d350e161a9838484ab05e412a442986ae10a20c1c17303051a8e34186a286d70d441b5500189b64002878c55b21e1428e03890a2a19701b48654fe586a23f927cfc4c51f3d445e1f5836aa22b0bb417382aea00f04e480341f580ce05d410881a283df07bc16f81f4a0ff14cc1d4507d81d2052a3a5c49705b21d2c3c95073872a41fa201c03320fd0ece1d9806906a6155c8398385089e100c25a84e520f9444e1d9835308ae0ad2862c52f21893e5e1948f968e971e643a550b180ce42c2392c74f0e4944463578658a21f0a6c17c4361805e02741b051098aaa442281ac16f03f6176481a5033a06615a2886c03d077e405282dc53f20b5421e8438568834b05d40d281a30536082a858c17521611dde3ea8776a0ff0d2428a907ea2030d2c880510b8aba0a8c7f1436386920d8a0cac16f032943460b7854121a1426e0b790c10402426a884c6af0ca942ae29690aaa20f14fc1ba4fcb82ea3f2a882c02500f5440e05e801ea20311141bb508582de421287fc13d090d43f62258781892e1e043e4878e9f970a847e550fb8a82427287cc5150a7a17642b450b18aba42c2800c5cf200143de2ed8568a1eb40dc03d50e1827e4382879c72509de1d3c3d050f186a601cc2308384a0d7017483545f18be215c2867c3cf09690a7e0e3851b07b20a7a3d9c05501b21eca852c13d219d1ece14a84490f6642923dbc5b90e4a1d3c3db509f8a52427a1b6c35100860db23a3c7e10e8e0b62877c3270d8a0d0a077c0d9085e00cc077509d82de4272876c6110ca943ae292857b0bca16aa874c6f90e9e1d941b9c34b06e5439e13284331405439614790a4a1c70504870c0390105426603090992149437e0ba8fcaa1bb04cc04350db8072020284cd0990e49436603090a4a1af17b481140ed805e036421780eca16f0d441b647cf8a4e1d562a7856e8e6b1d543e78061216d1c7639a871ca1ab0c8c15682dd0679434e2a990a9878242a2868c28f032943161a880432189433e22d82a5025543360fb85b884eb09d413782f88a9305bc2a4429f8af2163214ec29d053e0792865c2111fe9432627f8501003d431e1a5829520f24294845d08b0ec543161f7836a9fef0d4c2a783b11fed430e2a185b8a183150c1ba50bf8242053285ec05506e9425e02a9096a177185417c42a9854e0aa417c479d8f9e1e7427743a78aa20e9c85450b984f618da85bc75f1e0d42d6292856ea08705bc02985498a92410a859c57b0b5542c615181a4a13f0d4484f50af8bf215ba856d0270b4d42ae30886970c6142a62948572837306e417c5037a06e1d52853c02908d5427e023909ea14b05bc2a58194a147154c7fd50a182ea069284fc3bd06d9) (ReplayFast.packedGroup 6 0x39341c5909a9ac33d4c078866f1ec640a4792917500023b846b08e0522d23cec1c580611ffa3d7c200909b1c9945a60008ee107fa45a26b0c0f1078a438c7338f6709d20ecc01b808302763a24835844109050ece0788d611abe46147a9853d0a7e3d9c7af8f3b0766101c8be518581e2460e1e485750c0a3d9a8bfc02d0386405a8bdc03304c205fa8bbc05d051e06528bac0f10a2a144c79290291ec5434e29a81889ff312642334f498236039a043c065010d1f5629581868bdb1c4c10bc7a50ad1083e3ad820f02fd03c67a480011dc203c479d87d51d46085c010803d007200dc7928e671c0a0e2421781c322d5085e7a4821701e23cec3ea8ff91ea617b41c383890e0a3c922f6cf49042e03c479d87d51ff23d4c75185ed0a4614847928f63078241ea2f6cff91ea63a8c03285ed22ea45ec79280dd006a399c8bb91808bdb3fe47a98ea300023b8412b917f026604e473382870062149c0bf87110e323e343ac8f6723023c941e090d30bda3ab47af80610a9642128c0c42f06c545fe0328080a2f701948ba8f25006a45ec8bbc75b041e05fc0408133027245da8bdc03506c610bc7338133020d45d60329174a2ef3c141308e669ff33a8c7fc80011dc2008401e8039006e3c947338e05085e070c89447d5842e3d2401d87d51ea63fe633986eb1e091f5601d821700ca1f52078cf4900023b847fc8021007a00ec01c80371e4a3a8c7338e05085e070c8b580f122d3031c7265129872a45aa7fcc217075e1f82381c5d90e051f860328084842f085c10d43659e4a14a43f0421b86ca3a2210bd1291c0a00dc7448f4900c602141c382171d5a01741d78f3b088a152c1bb87650e4a415c0fb8192842f018c8948e05006e02148b4806304363d7c8948e05006e02141c3808f1d123d240008d611abe017c222854306ee1d7c3b18fcd0f4e45dc7a983c11ff2154c7928ea30346148c01a901f042e0f4c0579045061e07b28bbcf5f00c6000477085d9223e45ea2f6c54d0bd945ae29190171f820d8a8b4c3af1e7544a600080d31dc13fe62a9852b2142068c0c48f97030d1ba629b8188877f0c0c19e80ed85ce07c2000c3bf1d5a019c00091411e4a45fc7a4839507123d4c015cff91e7500060768e4d00023d241e2916a80030efc756806722823c943748e6722d2381401580ed1c9a44a47af80011e7643043af8fcd085e41cc1b18f530a1e154c1e386070ae145a60768e4d077e3ab48948f5f00023cec860875f1f9a019c3748e67006e02141e383c507763d4c7a484031e49459e29b818680030efc75680670002381408bc03722ed00061df8ead21be0a3403386e91cce03b4726808d00560ebc81e80850112110401e803b02423c947518e89069205b402b80d90002045a2fac03d06d10efe2fa8f53078e0efa37fc1e1030d0efe1df806501da1bfc72643bf877e3a22375c065027202022fad17f1e9245a40768e4d0dd2399c375917f0bea3a8c8b38f488beb15047a480590062145c8c180b50f2a3c140de91810f463e340c981f7040208f47af85f51ecd46062b485d32302090a8c1c5410e221c4c7c687a5032615a40fb85d30ce60904782918186763d9a8bfc3c501da39348b5d16b01111bae1c380890dd603b48bece4d22d704ec0b18e888dd70e1c7a486eb1ea60e3c1ca8f3b1e4a1f36034803d01091c0e1fd8f5e8dd73d241c380ed1c9a1bac79283891e7601a437fc085006e031470246eb8c0e0e1c0768e4d00b205bc3748e67007a14a48ba87e10ae201a40328e050a763cec744808d00560d2c06c84450dd61d941bc46e980720efc7448065026602021dfc0ed06cb058c72641f5800a0302078c38922d903b603180ed01e23c9401e83bf010903c607687cd004200ec01c8ea31cce148c1e28089212a04ec7828e8904c20364381817e81db018c7a4916b1cce07d47a990cb1d5a45d47928033085e1f3401d80371d463814291917d01da3c14130817f0e2e1c0407840ed8a4610bc019834902de401c74480d900ba03b437f86e90e021b7438c8757202e026c1b2517d870e0ed41b187351e751f360318085070e1f328bac03d078202120facf4900c645d478281f522f73c948a0c03d077602120fad16b1cce4504702802b03ea0e54217851508061f34891875b0076174c1078f671d46405c8bcc33b037a090a8b5c063007202140408387027e1f347828f25078219cc7a947cd80c61f347a987d5878e02123e6c7cd22d63d240a2813b1e0a3a243ea8ead05660f1489347d5a2d63d241e287d483eb14ec2a081f51d5945ae8b58f3b00c645de1d78084a2d71f3429f916b20364404744813922d145d63398f48a2e70844060517181f60c2c263815ca283018c01b9141010945be1f58368a2db0ff479d514180c600dc1c383af07760f1479d8f251e9245ac8a08ead0422415a8b5c0630ea6100c73380810ce604fc78251698ce63c128b3c3450cda3d8a39fc6f50de61c4c7c6817f202e064c0ca82fb04ba06ac18b82d90e7e0a5a8b2c0532209458e36d86d106661aea8b0c54b00c207ec88d421b843641e2880c05f2201457e161833ca2bb07742bfc57f0375456e1258280a2b315740d15069a0d23a328abc4fb0b4d06ee04881baa2ab19cc74651538cda3a6a8a8c42f1211453e2a68525229b17942b7514b898e44d28a4c1f70479))) (q (q (ReplayFast.packedGroup 6 0x6ac11681d0a3eb162c25e8694a3e70c4c7e74793897a1e4a8f8c42308e611328e3c779087116660cc8dec8b2316642c8850c936b132c4da515f8646457a249d1c90bbe124c8e387baa3df16dc80647e1829600dc3f051ed847643ba8f5c42323d311cc32084390fbe1aa2571c4c10622135435f832b1f9e1adc35c859515c52aae1888aaaa0fb043483e51e78b6e1aaa8f2c4c11365478e267918aa3c31d3c1ed51d5898647528edc4d50d7e13aa8eacf7102ba00fc04f80f3003d2dbe0a184ea8e77091c17e873a852f0c6426681150c8a05ac14b87410e152aae2608aaa96db1e743af4b138c861aa48dc8676853b0a7450d4ae38aaa042a555c6c9239d26d632086a8911f16c476c43e383d614c40c4429d87c624141818a2f053a13043668fcf0d3e467c56f859d111e11f45718b1315562db45b48659136a08bc08a864502ba2d8409b8e7295c7124419384d50d6e15547f1429d945e2b8c4b58303238205448d184c3053a0572571c90507c628bc8ea8303136a130c0ae80e901f60c0c8cf8b1315c6091c5b28b6f0c560bf425d82bb0e7709a439d87d70d2147563638a34a3a73df434651b1864e0c0c360834316c33ee426481e71f9d2d5e7b9841e95bf0c0c11a91b087c70f8c517488f898247621f1c3e312d52236268847d09d50f8e2678321120a0c0c7b991a30986057407c80f3013e03ec8e991db0d9a1b3c8ea8fab05862b7c51991d107c61f8c3e98b5705fa27fa1f1c32503621aac8c585b3111e22341f1821f162301b400f4adf962246dc56f4b5b8b6e472256fcb6116b62b7c5b584b90ea1475648291db0606130c0ae80fb0d9e3dcc8ea8a31045e27c28efc47d23bb0e0408f8468a34b13d48d251db920a474c261830302ba475e045814323b1474e261830302ba03ec8d18f73045208ec11a81e723ae3f3c8e98a30a3b3134c27551d78452475651886cd23a728cc267832113e202ec2db86ab0fc61f9c3e98733040e0b445ab91d18c46189456e4b578d1e1a442c284bb16ad0a761818685064e135436381e50d6e0d0430c80df04de0a7412a51cf8b3a3f3a8e6c4bb0ea1472e13d85b0a3933ed435551c78eda0f828e2c6130c6d470e3f187d30ea1470619386c7068546fe25d86230d213dae3218f6a93a7162c4e951bd9f5a1a428ddc67923731bbc3f251b79f5a462a8dac779086946ce1ad84711e3146c61928342a35f130c89a51ad8c921aa28c5c31b0c861aa23edd18b07b51e0e3c187e88e9f1d3c3ed51ab9c76058c74051a98fb21dc41f051a7808e44628d2c5030b4d3dd619182bf1ee9060e0228182a347130c3e151a18986057a8cfc32305860d02887c329221e089a818c0530722152c03d903106ed449601d8186876b0ed4892519d81ba04dc01f8106a33700fc084815102ae12d27c0c06b1f0146662a58192a32f1d243ba843c9c9b037c12a400180021004726519589aa1ada87ac5ef0ae141ce01490f508d540de0129105206e41ca89ec4332279464e2818636a3230fac80251878e8e1c9c0e84105828604128bdc5370092061a8bcc041030d0ec61d88574a2df01148c3516d870e15b230ac61504a93d9e0218368874b0e9485b4f058a6e01241b74e4d9e0a39327b1c02900f53d4e28184f30c6d3c9606e8277020d399e022827f21a5381613c81889b9714dc02490b6800300047b18e0488ab0fcc015c455089e12d2000c02b1ea600046e58e67070e0e647928f5f808645ba733cf051c9a399c8b64f05800203246e54ee184024482751c3a306d9399e0008dcb00aa3d7c0158f530a7a46440108043008200fc7928ea31cce145484380011b96015477086f700f53b860158f531ebe3d9c2ec8ee10ba6145438c917b0f2a45e478251919ebe00046e5805500563d4c29e83750002372c02a87650df201ec0008dcb004e00a47518f250a6e0fac1b7402b8002372c01580d51dc1463e29483b906d94636023907aa3171dc43c550858a8a42128c3c52b230709dc0c443b384c60eca79dc5270ad93ab6291901e876714840bf402b8002372c01580cf1c090d9612582b0805700046e5802b0042009c1d98ea28057181c8c38f5f0002372c0158ead0a8a462c379807b070e0d9479d855107fa15c4726852b04023a8c8c18192a3173d7c2a291871f1a406c0c982011c9a0ff479d836506e900ae30391871ebe00046e590cb1c9a462403d86f3203643040155189870e15d28c3c0011b96014c0278ead219639328c2c42f22d5460e0008dcb004e1c8c37b807b06ca460c79d43658002372c1b2838d00863c928c1c0011b960ff40648e4c8ae714a41de8572a2eb0f0c2ba4f638002033c6e54e898aa20ec42b94d618aa615ca481c6070ae91c0e2af81a286cb00046e58387071a0d921d9c1e10fa903c61e28088800303c41e280f100024254782421b851e240a000c0f1230603c47a9866f1ec63d9c8148f25078a13a410d8f3b0716000402f8e888437358475680f10abe0ff438d821a8003358475680671ea63d9c07884e9078a19bc7b190291e4a45d40008ee1076646148718e6707fa00cc79d8703210f421c1ba51859ece03c427483c5230a3932381c5d30e06107c79d909387a60dd4849901ea30b058c744ce890276122a8bed01f22d33eec2b44d619ea603c43378f6320523c940008ee11ac2013403480631e76) (ReplayFast.packedGroup 6 0x48e464b85790bae48fc5d3829f0f523f843d790c3179548fe01d923b81a62fca64bcbdb0076325a91cc51b0042071480b87110e2a1ebc3d59239213a304a91cc5790bae16e414f85432471435e86b8049007a2eda86bcbc70076322a3dac80d03fa00843da8cb521ae147480b87110f5e0bcc17481f701a2304c7f085790bae16e42a18c028f6b0bcc174880d044607dc0a981551fda0344609923b1fc215e42eb8c030a8601542dc83750ec61ed291ec2a120dd48ee5ff838d2471435e0688bf2901b0b8417981f1101a32d4433c15112c5203617082f303e212cc0a98151094205547f683f1101a344c60983d9038e25fa406c4a1096605540a98fed07e207f401d82e105e607c42bc85d710ce2ffc5d3851b101a2fdc0d1853b0aa648ec6054867838e219c84ec3d913b9219e0688bc690c307ec4ea485d88ae0ac2406c1fb0a8a014c3dbc7b7032507f617082f303e2427443082e105e607c40a982e902aa219c65a81fd043e05d400f8151101907f665a885d194a12cc0a984a902aa07f40ba801f06a6102265accb5247e303a65ac1c3038e324a0fed0d703fa07e465a50d7896612a425084af184a07ec7f34ca582aa0302433c86105c20bcc0f884b302a60ba4250815519aa2fec66c8c8710ce07241f88351003e05d410f8c9f10ba080460ec0c11851218617082f303e212cc0a984a102aa218466a8bfb183a321c0e4886721ae0fc2433cc870392054c0aa886707b2435c6624c1d85c20bcc0f8909c90c30b8417981f1213a0ba417082f303e22184200821d183a12cc0a984a102aa49040e3923d10ba007c1a883f110ce0f6465281f9185549065fb8beb17e607e40e2885ca47b30740e382e105e607c4418509d82a6055484e46df870e1b7a86bc3511062007a84ec18702e613dc00f486782a605544338869003d307617082f303e2054c0aa8c0f183a007c0b98c93038620c260ec2e105e607c44308cb1181e0d441a98d0f1a4e00bc2a58061247a324c0e18523202e1c447c6909d080230f2430c15302aa05d400f84f710c2303c60e8187192530760e1883290c31284259835107e20d4c43081c50a3a21a49208bff180600d460e8c0b0bb614fc1c585ed8bda1e5260ec4a109660d441f881c510d2490427b90d71839490627b835107b2490468490d71a3549060e283510bb621b42f98d1a90c313dc1a88861038e21a41ec8187191521860c38bf290bb054c0aa886110ba007a91fc1c517e548f627b8186a47705540a98fed17fe008401d8ba7073215a43d386f700f6032c02a8beb24730ff4601523784f2061291ac35706a61192919c17702ea0872918cfb9007e3f4a911c27f244518be0db82228c5b18b4317850ca16f13f4278863683a714cc8c690b7014a05820e7c1d305a2073a859c5e9216548a6189869e88a3114425a51a9897a46a48fa51f3899247ca7e9c4c91fa5488e29a818a9fbf13247ef422589ae0e042044221844a0b9c110521d8616488a8f4c4cd0642108c25c862923d1481e20a86d2a36f1b0c2e291b6a40b18ec15751f78ca248a28f2c11f029946de19686b8a317130c7ca4fdf81f63f4e189815c9f670c4c7dc83ed068d0a7614e8a1a8e7b0c9c363922e852f091c14b47378e7a1cda4edc6431ed926ce260921c853b0a749028a2e9363091c15d80bb052d26260d5822b1f4925ae07980e7884e039a14ec29d145d2416192823c853b241414e8b6f12d50a7651a829d120a276c19084cf13120b0c57089b313620c14261815d22be03ec11485b105fe161c8e8868f0fa21f647bc86f10d52174c20685e30b5a19a478149b1920a0a744ed898913660bfc16184cf0642481c3e88f790d5218ec32089b108fa04848ef814d16c7052c554c039010926ce5708aa913652b8618386cd233d2aa61829233233d26264c48a0c935f02ec8fb82070e5e1c9a4c4c989053a276c2c38aa905fe133c482918b0fc61f4c8df868f0c4a26bc182815d01f62b72554c2ff099e12dc8db869293133f4c14e890513b62b843668aa90b6e0a744828b631f6648bc19289889f670c1c2e9840d243d2d8e3668b5d060e174c8d1815d01f60fb490f4ae1899e0c844d9830502ba2d8c07480fb15c20bec1238643057618a47d986a895530a74482923115513f4e26191e496bb0c1c7e74aa993b608c42678321239216042c385891fa62aa41828fde955348744d98aa902ba134c5ae832502860d04919c6cd14652d76267832109d61b3435591c90fce161c3788b5ca4630a744ed81ab045a02ec19082070e661f9c35546ad899e0c8432486ac96df130c182815d064e1b1c26a8b6f068148be18082c5068148b6878903d055d3a162db89f09c8b3a140b18e44a38f471c3eb522b8b6e1aaa914c12105611aae19084cf0d552d7620685df0b122d72913c4d509d5489619386c10681025e1e88096a44703ec0ac52218a62061a90fc6cd0d3e3f3c8c9c52d232616aa90ec6cd1f9d486e0158408a4330be413780df020d422627e9088a42f12f434952158356461a909c67f0c86091c3f586a8a4230664164520f81c2483630b8428a417419c34952098c323932903d1bf135d46e633c91b90d511ab608a86ad1ef605aa902c4151461480e3a3872703991a9e2db86a6a4030c141a051ff8a6a14c435151fd864a08e41a151fb8b6647e61b88408a3ef)) (q (ReplayFast.packedGroup 6 0x27ae17982e102a2055405680b1008207b22b8cc830ae244cc5eb45719906463c68785711962014c4f58d27071a152c78387650e4a064c0fb80bb20ae30f24f5ccb105e6054c17082e905de05541a983fd07f6154461e8d57044e080441a801f008200fc83a8c9318b2356c144826713d515c6641918f1a1e0bcc17082e905de154c0d1903106a63f846058607008200fc2b88c9318b2149c8948d5aa063320c8c78d0f182e349a7c7c38d06e9347e0a881550155320e48181fc9863181c8ba4c17871a0a72605c15302aa05d403a801e8dbb3e3c80b44ed8a563a220c7c0470211043e0b78f8d0326063c276810f0db9300e288856897ff04543248c8297f704ec0348c2b071630c2381c0750e052fbe5e5838f19ba305c5e74bed851e27b25f5ccdd17a52d7e222903092fb012c4be8bfb019e03145df8063185125f606a80d3019a2e9c0318bea809707f45af813b0095219e1ca829c900f219c403838b072a347a433ccff1a120e3c6824807a48e348a09dc52f007a0eec4be404ba0de2d7c0258807007648ec5af880705c20bcc01d81eb10ce00e4025813b03862fb209dc2e105e62d7c403803b03d6302c025815124922ffc8a8807f053a0e2c1ca8c03180e0ff409d8beb02c62fba8a8cbff01120f148a88c06a493070c4b1480782a6055400f8151100d491e1c48d349817491c60580d30095491e5af81fd09660bcc25482e90a4a17ec1e385710a9a154c2a8821f194a1022922c0390295490617982e902aa0304203821ea4732f9c34b8bde97e70ff461c4b5f97e62d7c91c410182a6054402282770286040291fc3b706cd2d7e9208b5f096612a491f8551081148fe9208b5f03fa17ec292923f24870eb42b8524185e607f42fd852516be0ba465290ab043d48fe25984a9081142ae2a9856e9f1f3e3c0c94b5f83fa17a4855923f0a4a42cc2a68b5ea47f2fcc91cc04b181603445e95223808a488a85ec40b053942ae5f9804b215642f40688c0aa29b0f2c14e50bd8a9a07f42f482e105e607ac298856ea1572fcc0fe82e105e607ac5e9854d0a62453266ecbcb07162f1a5f9cbf3070e012c0fe8cdd07320e4c8558c3517fd42ae85583fd186a031c61550ab986a33fa66ecbf3070e012c0fe8ba7018e2eac1fe8bcb07162f1c61ac52f19b92fce02590ab17e6034485e4c23809e014461a871b184542f6025923902aa054c7f68bff009614f487c923f0f46300c80d90bc97e7012c8558bf30bb2490491cd239182533962978ce4a473100491c5241809603448554bf3809642ac0688bf2a10f0edc66e4bf397e6145c91f8c030a7e0154843523f87fa012c91cc0cb01a22faa855c04b01a62e9a84ec0611ff940ee3308bde99cb0fa48594ce180aa0dda660c3fb1795203613f8108877b15ec81d410586a20d4c1e5404b80960ef466881fd0cce3384336810480970ef4668909d00962fec0fe880d070e33045df8399198a33761f48366998300f4662838b1fb60314614480d999a35844068bfa86c3145428b8cc50092321a082ccdd21563392025d09d004233341de8bfb03fa0bcc170850f0a5e14c42968cc503d6337491c804b19a22efc1cc8c8702a20d8438c817f0766095c0828cc086c305443ac836112c548e666e8c87198a0b841778039189a44a614490c98866430e1338a02a13b33341de8cd103fa305c662815502a641bc00f8bfb06a63324666838b1ac22032837c151100935861e2829c982f14bc1db897d87d20daa1dec3bd12fa305c0fe4c6780aa01ea60ec28d21b125f60a9815521910ef60fe8bfb05e60ba41de8bbf12fa305e2fd90b496bf102c2b8497d8a9a154c10f8c1c8bdf14942f7856e877b0ef40fe897d199a0f242fd857492fb331401c8c4d085e11bc29284a9095e17ec1e385710aa2153c6648ce108c60e242218b5e8f6717ec8ba43bd83fa1494024803d008e305c1de897d189a2efc29d85530aa2153c64f8cc919c2014c3d98c67192e11046b0813d20de0a3486c872306f31d8c1bc4c1d82aa030c60e4d6199c2327c6268c8705c20ba41778cc105020abc1308d13852227ea64bc15305d20bbc0948131027a0aba60bc03d177e00846668c170aa615442a78c9f199233842219030982f17ec097497d8ae217be2fc8ce48a3b14a41de8d6083fb07f428e8bfb0bde331401e880c8bdf14745fd8cd503fa17bc0e48c87007620360678bbe8bdf1284259835907e214745fd8cd505c20bcc0f8909c8a3b07f401082e105e607c428e85ef1a1e20345eb803b007232d46498c59182e25f41e383c51a8e34e4217912892fb349c01c803b02a225f462c8c9305c20bbc1c4838b1a72351c1458cf3050209844eb4c178a3a303c1fe80c71879203628e80d1181d1ea61fe8c3c8bdf303c01e80d117ad147617082f303e207f428e880d0bde071c43345ef80422e9c01e803b00722ffc65a8bf3182e302c3d4854d078e17bc79d47a997da2fcc5ff82e105de1ea260bc51b0bb61e5438987a507f6300c1c5853f0ad12036068851d0802032c5f547b587b20e6480f47ad8f5a1d6480f47a9982e0a24219826714c9147640681fd00421ed43d490d7038a147480b87110f5e325c5ed803d1a25325e0fb82f305d215e42eb85b90a86325c01e8fe119fd325e17982e91fc22f2a3d4c2e105e607c40fb82e9044612cc250835907e2) (ReplayFast.packedGroup 6 0x15445f9809a985715445f9c5250bf6490a1b0c09b12fa0d841c390c5187a2fcc1c98399185633fa5f9c36112fa026c1c390c5187a34241c68bf31a4530960b98041003d0d861b080d519a12fce0658bf2981f14bc0218c8686c325f404d8361181e00a40138c231915303e4be8361181e0d4c6128c0b00863314615c0cb07fa30aa612c97d06c2303c610809b1846490466280cb1855308e2978ea29843308404d4c0f92fa026c6078c21800610aa607c36107f6308428a836112fa0bcc174821f1846327c66c8053196200fc6269037199a0eac1fe8c0f13e1308e92080cb184a32d40298ffc98430d841a9897d181600fc66a80cb18460ff46104cd587fa03246144c2387f6157c0658cb519aa14f42ec87a722461bdc217807b07fa308a66accd5196a43e46144cd586e202dc65a90f91fb532d625984a9094212bc1fe8fe699171474645436192fa03541b04c8787de0dba1b0ccc900aa026c0a88155196a026c215853f02a201046438cd5008633141b0853f2125335605881bd0f2a40741ba40b387da02ca65ac0210052009c6628c8707de07a40594cb18856026a649cc930bce042a649c4a905d20bbc257861d0d2e1ada63dc3d318b3145480f45e78af61abc2f385d0987b33441cc8cc4981f0804614451d808214725ebc525215d2e9634b8a5b86761b4a406c5fd228d043e022810e8ae301b42b847a99a460e34684474b8a5e0d9a39fc121029515c60aa91728a3b14c40f4818689db054440a44978a9e42a2215c3ed20050f5e0a8882084930e3c14e41fda29e10220fcc0c1081105a62928e8882cf0e2414e410f83c6488204dc10f01362f5c1d78d27078e351c29f83c51a720e1c0a981670ea6406c880866718f6357c339806519e60a9409c812682cf043c04d8bd7078e351c1e28d3903f2343c2768c930a4600d41c3815302a2460462c8039020604fc0fe409b8136349c02a81f91a1e13b46498035021e0e1c03d810f02ce34e41e18d470136349c29f805503f2147468741678136349c02a81f91a1e13b46498035021e0e1c25484af08de059c63d846500f6043c03b809b03f211bc1e58d271a1e0e1c17084a10dea1bcc7e6901b214e425c8808d5b1abe150c2938611225a355c31886af1f9d059e0878077013607e423783cb019230f403581670136349c02a810f070e432c658854b211d059e276810f05e60b840a881ed0096036e20580b0813707e468784ed192600d408783870ae201ec2b8873f18b213b4649810f075a351c1d58d3903f2343c291803502da0d241c38ba505ee12cc0a984a9095e1bd47e6871306c6407c0bf8795097210ac12b82fb2336303c0df83d701361b8412483fd187a059c06d8165092d059e0b381690e951cfe08783ad1a8e0eac69c81f91a1e0e1c81b8571809e1ea228ec5710de513b6276803b17ae01040678c0e89db043c2768d47078634e428e84a10a560b840c4827919e619ac6af854f0c2215bc31886051f9d147608784ed1a8e0f1c5eb83ad1a4e07e468783c31a7214ac1c3815102aa356c85387532036425c6af854f0ade181c20c80ad12f913b608784ed17ae0f1469c851d021e13b45eb83c51a720d140fe46dd8a6a3812276c0cf09d915c680d8f8e89db043c0a88155181e102c05641f983f2320c60741f9821e0eec5eb83b71a7213b40fc8c930a6e01240aa81531fda008c1d18d2700aa0ee46a3853f070e01ec3798f8d20363384880866d088231ec6ad8071196243641468e05029e04aa276c1f91926012408783b71a720ee46a3815302a219b44068d5a83f3043c1dd8bd7004607e462c8047021e0eec5eb80230772351c1db8d3909da14763368d5a89db07e462c810f0772351c1db8d3902a60544084827b03fb19cc67941f9821e0eec5eb83b91a8e145c1d18d2700aa14fc1db8d39070e2e9488286f30cda19cc333901b1ab633cc6af8ce12202110439f910b1961043e0fe8003021e343c14e81f9187a01bc0318d2717ae0e4c3828d4683f313b4658829d021e343c0fe800305e60b8417482ef016e058c63d806500e62f5c69383930722351c69c918f213e3e4462c8d5b0a3a324c0f9828904ce30c466a821d03f232d452d451da31e0bcc1709167186207c2276c29d021e343c0fe807500ce349c5eb83930722351c28e8d38821f0a742b88bd707320e3401483971a8e349c69c84ed1926148c61881fd0026000c6058cb1192601cc63d806f187a013417982e119aa07b40fc86dd181e02348bf810f0e211b760fe80031a3d15c60fe806300ca15c461e45f18be210222b8c16318f507f62b88d470dba303c0fe923b1a1e48fc0628c3ca47f05541fe80c11a4e084429f838b19620184847523ba47e2f5c91d8084a47f15c46a3815502a60d4491d801f02ea32c42a086dd03fa014c91f8c3d07fa349c1c9908ea47f1b740618c0ea11f0554847523b82aa15c46a3803d17ae1b740fe8c0f2476349c29f839300aa030c61e908f818207dc1088375211e32c291dc03d17ae1b7460783fd018630f28a8c533247d1b762b88d471906343c36e803717ae40c61cc829c8dbb15c46a390311a4e0fec6ab853d06a6320c687851502a605440aa80ab1816007c1fe81bd196205cc61e8c9300b2080401a86dca06315c46a390310539320e0218c82a0630e4c1c58bd71a1e00dc641c3eb2005)))) (q (q (q (ReplayFast.packedGroup 6 0x148e6048c07096912ce3658fc28857087c111808f16210e0e2d28346841f00a428a853f00f61bd43798fcd20360d8c2398ce083fb037c30a418580a644820b4c04706dd04160a981551849040629690ac81d71a5c06cc4e90da102ce1c9839919fd0236133817e80af14bc843402d80b2026c016860117cd00b60468bcb00ae13c40828bd3013600b466e838f0855023602b838300ae156c5f1855f020a2f4c04685710cce2f3a046cbb302c60ff45d54057820a2f4c25482e902d22f6c0168387041e2f1c5f58349072a0ff45e78bab0e362ecc0808bb702da00d4075818500ae0e1422b8be30d7612ca02bc057020a2f4c29e809b02a20554001807521222eec5d7820101b2064c38f87130dc207f404680b3174d06160168105041e2fac5e98bc7072a2f3c38d8bb307fa2eac0b48bdb05e60ba41778bc3030a01d45dd8227055a08045f641859786083c5e3802d020a2fac5e98395179e0e1c1c284570cd22f8a075c10517a62f7c075866f178503ae5ef820f178e04040168387020a2f4c5f58395179e06140a1815302a2040c00180ea830b2f7c5db8bc705c20bbc8948bae820300b40828bd3041e2f1c1ca8bcf02a2148c5ef818502022ebc219896e830b148c04d805903c614c417082ef021e0a140c24523813601640f18531005a04141078beb17a62f1c1ca8bcf0e362ecc1c3816917b614f417482ef24462ebc29183850882115c91b8bc3056241ac86f8bba896704145e980590966026a291c02d020a083c5f58bd3178e0e545e7871b17660ff45d5816917b60bcc17482ef000601d436e8bbb044e2f0c1568201051e159c54d44b38cd22f9c5d28bc2841f00b41c38c35013503ae1c2866117f500b602c809b041e167c0f381e303fa2e9c5db87170e022f9c0168bdf0a461a5c813402d820a2f4c016866d0cc219bc5e78be3178642942598bb3175e099c06c80ea8b3f167c5e18be7228601622cfc10517a6026c3378bdf21062f9a259c4b300b1083e0828bd300b2026c287852f0a6214b45e38bb717be00d41078baf0cde19b45e18bcf0967050c5f38151067623ea0b4c10517a6026c2bd816917c62f9c259903b0a47016404d852d0d2e16a42d381bd03c60f4c1f48bb70a462f1a2b8c459192d12ce04d810517a60fec5e58cdd071e14bc215d087179d0d86819819282d30fec0b441fd820a2f4c02c809b037a079c0f18ba7176e00b43ca416997962f9c0b4838700b2026c2f381f70426324c5dd4169820a2f4c02c809b02d2179c0fb821307f62eec5e5854100c2064c643871f19ba2fbc1c5871319ca008486b81bd0f2905a604d857b020a2f4c14e83fb19ba14bc1a882e109422fbc004810b07d2169a082c059013614942fe81690a9a45b404d81fd02d215345f98bcb020a2eec03085e5190d07f60b48bf3179604145dd854d013615ec03080590bfa12a41748bd720961adc1c38c4d0ba105a60828bbb17e62f2c04d80590bfa12cc254840902d22f8c8c4806102aa1e846438bb303ee01ac060416980b2203404d410597e6026c02c84b3095215c40fe4059885605a42cf82f305d201641118cc102d2167c5df8bd308560ba402c923318420d845e7897d06e20e3c0828043229904160a98155003e041414e4bbf813610ac17982e900b2088c2f4857b02d2167c4be83ed06c22f3c292851d231e0fec87585a7176e2f1c5e581bd006a0e248b5842d2471016661080591fea01640b4859f08560d845e78bbf12fa026c5e98c2b17b6176429e8c3917960d4c6058c23007e2f1c5d78395226130e625984a923f130ae02c8c2120f101660b4859f08562eac1b08bcf177e026c5dd805918562f2c61c8bd3071e426a61cc1690b3e026c1b08bcf08562eac5dd805918562f2c5df897d231e2f1c1c4909a98572eec4be8bbf18460fec5e38bdb185230ac5e94c298a2a0e547fe4c21984225f22f2c1f70bce2f9a215c36102d2167c5e7897d013605441f6842b07fa320c0588021007e01045e58bc7037a2ebc5db83892309167e2cf897c8a47148c2f2459f993e32c21b0cc290b3e01a464f8360985305a45df859f07fa03345d54bfb88ae2f8a2cfc1690136167c6148bfb12fa431466e829c97f7327c614859f013604ec215804b17f6019461c816318e12fee0318bfb053930e6032829d0716058c6364c29985205a404d8bd3193e10ac025806300ca30e40b18c768b3f0f142cf4c9f800600dc0254c9380c2321a2f2c0350bc9322e0308fb68b3f167c0b4897d070e0edc6458bc6841f44f4133820e9917026c1f68151085602c4010803f008206f45d78bb7187a45ac38c84330eb22f7c2968be70d2e322a2cfc3c50ba60e1c6148169013605444be8bcb17a614fc64183ed0b3e2f1c0588041223e06f45db87a50e2630f2614c3c31851322e01a8ead07a642b2614cc290ae930f601a8523202d30a62fd809a8b3f05440aa80ab0b3e02b22f7c0131e95179680f8fc1202d05a604d8169085625f21b0ccb1009505a61b0809b0006012c02180d5198a17941c68397199205a466645e581aa179461e8cc88bcb000c02580d501360d8402a85ef193e30a42a685e5189b07dc6434c29993e33646268fb7185117be2a985ee990f152c88d4c4d85e60ba410f8ca48bcb0024005852505c212842bd85e50a1a174464985a7014e16a261ec36117e7) (ReplayFast.packedGroup 6 0x1b748f98fd31f7214b40fe857f064a06e41f685aa8aff2f9c4b98fb90dba0c1c486919f1fa607f48f98fdf0a5a054452886830afe0be43538331203a18dc8448ee50b6e27d2353cbe7060e24348cf8efb12e63ee404c91f30b021b747ef8a51011608a44d790b7220a34e43538a909a730aec69c49af94d62a6456385b703560bec4d746a7845e16dc3534fb5847a0d0a353cfb50d4d2f9e5f38a209993131c07c90f297cf294c8ed8be715be29448e48efb12e63dcc8f382c51a1e332417e8a04a3cf24944a285b7045e12f42c28493201a177c06282d11f054726161892511fe343c2db831f1ee625142c284cf2391476e5f38a5114a62b7c48691db12e63dcc50289f5148228e490e84bb0b0a026424951db95be022c11482fd12e63dcc664c9f523de28e25f3ca51121a476c1618a5313c60bfc6648fad17cd476e045823d064a0d0418289728bcb04542f251d5823e018c0a650d381f648749178fed85ca3fb2482c905068106fe17d81bf04c60964869468f8b0e1a3a879c0a502b506460b790f30321470e0219054a35b36646cd838f1b2d40962ad9024a333108c1ad8434a3130fcc309518586320c84591518183560bec16c468f8c4a1a3a34ac2fd0d29427e26b909ea2f33f4c918810684bf1ca416c825f039941ae6048b81150a16245ce4c09a0d61614604506ba0d62a0a1c1c311070545ce18882f8a2db14cc31b516b8a62169a8b3c0170022030233cc64508e619e27fac2d7048a3fd410151658c522e3a8a7c62315d9451e30d842704a91a762ce90ad0d392c763218b1ca27b005400380aca27316dc356513185fa2f5a894c0370159448e27885d0a2430944158511b8a820652882c6110cad33361958ccca207154428650eb884610da86bc611216e195a77dcefb15320c6c55e505185ae09640e545e58636192482885e4a1a71d343ee868e85ab07b402082098a560622102c20905aa0812865d1c323c51ba602486e8a15f001c0078080a15b07c40f6804121a5343e68789f4a153010401f8280a14f429c58e8b22a14f190c3228b98a14b145c0bf509f88120dec20f457d8afa102284dc285008a0a0a849c00d000602ba847c019001602aa843c037225d420e18580fb1fda487283cc3df0e9e1e4a835c58b16fd3f061f685ac8cb7140c27d865a8f97161c7e047438e861f2a833c55d0cb5412e0db8096a07b05dc0ba821e8c5f319c3174f9985fe08c42c38f992077419c347503789b21aea819c5310b5106e634481b88c5f08843178199003d2fce3438bf2a04f00fc0208286a03b278c1188a509abf357c1114ead9d5a1b7280bc6110aee18c23c1c7830895400e21384b49ffb12e42494ff5831a0ab27f6cfe722f20a027c7c79320ce3e3a7f3c2810a6a0a127edc76d0eee0f7424a84349f830bfc0e890670d2931b62df8c6c9f6f0bfc8df4f8f813a162c0e74f89835616fa7bec4c50b361a8a093c06b024d32c61938cb09e9716dc18f8f890a41081e18f85b7040d3c262b385e28b7f0bfc3d090670b7d3bf62ad86569df70c5c18f8b22889b19142118473022a1132770c55d0cad32c63628cb09d5b09ec7e94493845e0c7c2db84929aaf17246ab4ea3a0ae000c8224e8989923ee40f386a29c0b018c033821c9abf1734850821c9ab704742cc46a7862e1a9a2acc5590ba1355e2e5862c9a8f1b2c0454d398c863c2258ec64116390c2612582ac81ff0c2407f80a302b1349e0408d2700720562693c0370101348e815868c9a3f0f3c2044d0f845e294267fc037010533ce2a7865683eb018c0fa808499cb0f1c2ba4cdd885212d266cc31f136909c613882f8825b01940964cd5864e0d02668c06722b1333632886ba8b87170c35d4cc9a3c6284a353c6430d4d3316160873e99830f3c1f8840b1b9532d67ce810a9963170c63843478b360d1a64fc06300d6052264bc11f06fa11a2643c35b07bd06d634481b505f1320e031808498e3136c35c4c6da2e22ce2633c0bf22050a6610182d70531313682b800320a930e63188282985701c40d14c258c620a1207bc0f701fe007a611c5350c6130862199122981712ec349461d849e1872473c8e511ce1432604c58714ed301e10f8c070445300e0ae8c0302bd1f5602087d4980f01b48504c03807e02ba5fdc15f02ba00fc82a4bf3849e0be25f7c4f509e2196a136c30904d92fb630b850c84db07b413682f897cf29044f18be38976161c34945bf8b1616fa5efc5b30bbd1bfe02086fe97b716147be8bd78b0a485a2dfc09d03a116f62de85bf0a192f2e07d830b02c12f0e185815c96270c6c589420f8716083a5dfc54118052eee029807a976f0e4463341d38a66074a290c31f23cd0236290808c976701547c74baf865647da059c0b319b92d861888b6097570e6c8b2468180a63b82019c0332301183e340860e8bfb133c2fe45e58636179208bc069022d2e9601a8eac8bcf15542f34b1180c2466254dc307244926ce1cb90a6901b00cc89e47a185fe47d23cfc4c123b50e9602383a48ee7017c3cf47179dfa198433486671df509ce0a8877283fb09cc0fe41698a6605a2370c30713651b7626492288d530f0489c461580ea40f22c9c68302a20c4c35185a10b2612d4212850c8c03057c91880ae8bfb0c8435445e5899646b22cfc4d506561ada0e9c367098e074a2b8c30f23a9)) (q (ReplayFast.packedGroup 6 0xbac1788cf125064ac4039871b08b2354488e855f245a0ff46a58caf044e30ec148820113d94a0e678868705d61a0c178885d055a4a0c34386850ab64a5a42ed0df10ba1852966c5f31a654b2e0288f62a5474a8c67c866d19d94926344868706a64922819c6890d0640cc2d381e907a62ea40178c58a59319ac69b52c789d24b1619e9052a1d343a403d52c38d0e1a0c61152c18d0e1a142ae86549e4b011479252bf8d0e1a1495c52bd8cc232e277ec6870d0a3bf295dc38b10194ae62ad84570ca94ade68b866d1a0d4ad669692b38cda34828b0c6611acd43ce2a08053198e09e466f90f30f4e1bdc7b142798d0e1a0c13c50f38d061a14289866d0ad2333c2e980d919cd39060358e4084f309e4879405b80b634941fe80cb1875016e8b0805b1a96100461d52b1870e43c493652af8d0e1a1432a865708820a348455293870e4a4a956c6411ae14aae3028d32a117422c3d652a98c0a2fa2881c6890d0e0d4c88152a78082078482a41e38c06078a952c68909620bdc253849f1a32340c1a99024a54719cc3378d3ea5431a1c3418630a53f19a400047b58d061a1406c927c8047008c28887b4a53b0f6480f529b87fa30ea0f1c6890d06078c819529987f62f72943c3871b953d8e1cc8f62a4f7014c1a986890d0e1a140b9927b0a1a14d494c92870cbe115c34384a70d0a12b432b8466a5334a6434386851aa234346a6865f005201ec22b86f51a6e3f344d952998d0e1a1494c8d511a1a197c1cb84571a6d4a66343868507360e6468c8d07252f115c32f529587260e6468152939b9649b2948cd3707262f42947cd1d071a2fa2946c33d0da54a2e9458bd11a420e34683528ba5162f241c88d02a5170e241cb8bcc99e71a1c3428cf2a51333b41c78ceaa50f19bc6b5527399fa19a46b84cfb99f649cc6765285a50a0e2c1c78d06a50b34841ca8d02a507354433292819846353293fc6731a4149f6334866719d949ee344868702e60d4429b850c9fab1a2417a82eb0d0a3f546518ce90a8243e488f8cf70ba6155c7f085d09fab0d4c34484b10d0e0bdc253849f02e63f54812850d0aae49ec3348d18a4f743e493cc6691acd49de6ac90f91a213f5629885351faa15043378cb89fab3f543378d5ca4eb14fc2a08ca899f719cc3338cfaa4e719a46a05271827634ea860d0c11866309c84e8c40a183406c7c690fb196e4304654526f9956333c87d8c36a4db3494686838d17a949ae28a85131a2d496618392588057138c0155269860a0562933c2770c690d862a08360a4cb0c0c11d8342a4c700a428d8362a1bb0f148994f3180ca00e486e471d8e3a36dc78883971e611c7638e8dc1071a3c6a38ec389072236b2119c06103f6421438e8232a0830a347c690d88fab07843ea47ad8a96410214fc3d9005e1eb414f4d979b2a0e246cb526194fa162c5ba525f9a1e2aa292ecc830811496e03381a293cf16244f352598d9a1a7a92bc4c302c1495618386cd0685494e18386cb068d1fae19089b48a4319fc0d587eb0a41471e8e6862b238d3a261888e88889b133422640eb8bfe03aa107c055041d2ede0138bb6928b0c644a2408d80620232825c0bd2095487e17980590b020b840f845938992164a909c4c1243d10ae81e842aa3d7132c8f5431b8636484a916c0732459494622c924ca49f0a0c8c682808d230bfc3484f4981ea3d22197c32f05f13f9e26b84648947128c7f3524d80e60e12925c00d000602aa924c55f0a194906849815e84ff13247e9827f2481491e9198daf9b4a36bc6dc524389e20e12920c30d0d4548fe00a8007015d48e60b99238a4771324351475d86021d7207bc0f702b948ce9198f13071a3caa91cc17703d948de9198da51b5f0e2c6d7523387260e6478545af8a6216ba813d02720a93d262138f488613048418452299fca0d9c8028533050d48962648fb9011e1802911c5270a560a0a741c6451d05485e321899c99bb0c3431686a2849b0934178824f19b947e61b580090a1947de27c85070b5d449629891249e9309347a451f5800a000c06051ef828a122a8f3c069007602128edc03b19054516342824b228947262998630a35327bc11589d8a2cb13f42788630987305cc0bc850b09f230e28a7c47714d93f9e2558408984b0a143088fe718493ff62c582ff2351343e007800302112516266811502d51cde28484f70c6d09a639b82688b9314847d68bd6837306e4510411d823a066415941b983720c9c2e4922f121917ae31a818302b10a6e17c829b04390a9e04c83f084170a9c10545c983720c9c4b98305068606e41938639128a1a144b9830502a23e8c26d86b7201617242e58cb5047a3dcc2f585b114a242245298f650b0a28e22f5c1510bd607640ac920905f125160dc8973060a0c9c1a181b909b61a144b98305064e05447d186b7201617242e58cb50b6618e4687823d1ffa0b0c7b9892b12ae25644a282fd201932d60a884c9196944162b3829ca1e714d43195089a112459457c50898c4a453a7fec1b912e63bee1828cd48d4f459c353850c9a73028c07c8158825b42bc0964bed807602025f3c015001e03024d7cf9d17da12d2353c5ef003203022bfc4db07f6402a1c1c61904a906e652a8a2117ce29440dc838315be25cc8f98fb90b0202644fa8a391ffa29020dccbe7060e24348cf897302a2) (ReplayFast.packedGroup 6 0x195a39ac3710d0e12b434284a7206a32ac39a880c8ee747445194547807609dc09f8485a15e041a1afc33f06e230bc2f884851a6e0d7c1e544858be230bc19f8279078a12142ab8bd4890b212461785f1183610742a3833f030233843da82770286060c2878531090a31cc3d287a31f9a406c3b98f2518fa008c5f881e101aa31a2242c1430c760dc425384ad18de11b42424c6f84f235343da84f104ee050c7fd8c6f195e1d4c82082c899c3212461785f1183609e420e8547067e06046e58d4d18ae20343a9901b0ee6338463c8441027a12126e5c0550a8e060428a905b18e7174c0c0856898df06044068f2518ad0f6669d86ff07b130be19f8c2f24fa34da635d2c31a7d30be617833f109206046aa84e9082628ba62dc44905262842617cc1b1092174c2a38181223e1e8c80d87730cd231ac4fc8bb31789306e19f8fcb1a19212642485f08ad7198406c856a96db0abc80c48499092036419f83711a6e0f2c93e835f868a0d7a2acc6890d0a084c2ac49f980760f1480a4849867e355431d840904f249ca41fcd6f1a3a4aec63147b5808a460a2b5c2791a7d146631d87b524e510266aa86611add0366341868501b10d7e3308d3e867f17c41e184090a56060419f92a106be341c69f851918aa45bc3328cec8a33151c02a8685086620343a9901b06ee1904523435f867e198c204833f0be20f0c31d852b254219ac84b875f1f9a060468b8cf906be45bc2178c5e86bf00a4931835f16da0f4c617433f8a3217c41e184090a5606040b992a10ad60cfc41f8ce3000214740688c1a907f1a24343854f0a1a15bc2fd8d3b109235722b5c3710d0e129c34284ad1a32153c81a92af194d0cfe2f883c30a561464344868705c6129c175868502e615ac2a786570caa14342b792350c0a0a9419f883e909310b4424456b8b0217c41e1852b254210246718d411ad610b462d854d0ad6175c4fc4c5b8ade18146b8456b8ad6290a28cc5f1078614ac0f186070ade153c950851916db357469d894b8cc6000228cc5f1078614ac950840903c6181c811856f0a9e27e429d90ab069615e44a58d171a0e329c68c851902de425c3068b6c929715e429586070ade153c29d90ab06961a0c342851b129634fc6a08d4519561834369816f0f3a0cec38f904319d9252e29586070ade153c29d90ab18b635ac65c894b212e45bc3b28cf90e4a410a62dc9b30ea6406c5d9494b894e0dc4256846300ee1a0c3428d6b1ade317c22186d3085e252c19d814e93f3060468a8d3d1ab2359c014851b212e1d7c7e6846b006635947338c5c8e8b316c7338d5c87b30f642914721946a3a1451845f183020a72277c1fb13e11026277852b06e212c425383c70faa476c20444ef8a564aa42778be10aea15bc1e1854f17a2198c5f244ef8a564a820c0c38709de06042f887451fca4a2c4fc8721251d30be34486830bf6169a4fcc181070e1d147f284ef0be24a2c4f6c7211a651d161c38dcb0be2060427782e305d64a2c3a289ed13f20d0c390c4e90e4127e634186851a66181436949ed8be20604277928b13da106c8ba49ed830217c4390928e8fab153487a47458962127c0f187d507e11c8634186850c0a1b422f8c5f1030213bc94945f1830213bc1c38dcb0b8f4a545e6838b17910af634186850da106062778387007627e40c082090dd2171c69292850112019c0328c731952018c61984b1094e0bac1788145057a33aa2e3c4ef03021ba401d820913f2018c03280670b8e0e2c95845c7870e12c425382eb05e234346538c2f18de4a1484a82bd19d106061c3808913f2018c253801309de1a24258868702e606042e38d250a564a1c28645c793f201942778c7300ce32a40318c330962129c17582f1057a33ac0a285f0857b0ae414782ad017627b420485670b8e28520c0c9f904ae01940338181071e0e2c96782b90e8a0af417182f118ea1c84637474585c60bc46558ca70e43050495c42bd851e4344390874505794b3e17182f10be205140a08ce9257340a414245f189de0e1c6e59284830327e4031806503024ac44fc806309de0e1c25884a70a5617c20c0c9f900c6129c03284ef0962060495892878a9a10220c0c2eb05ea27e40318067043a004c344868702e61434295818119a63ea48d449f980760e1c04244ef870e13bc8f389f889df4ae494b84ef250e34328b1c4a70d06458c6aa52b989de0e1c1cd8dcb2571458e274860922c54ae634386851a0e3f2c95c8d189f9719a43308ce904f2345a5d6c6611ac916362bc85d50b1927e627792871791155e3308be089df05cc343868906a613bc2868557094e127c25882f7204a49247e58399070e0bd4175868523ce2ef45f28bdd06fe0ff41138bad040227cc32089f889df3f2c1ca8399070e065e29a85310a2a0d241fe92cf009a01cc03a8069176a2ef45e88bd917c22eb42a083fb17ba15e41008197257e2f920cbc16f0c1a0a542778725032d4b3e27883850a6a479c5e88be108ae19845f24fcba52e0e1c7e591e717a94a5e0b9852b22053f2e1cb8359070e34dc94b8fcb259d4b460fd89eca59f0ff4958cc3b223b058c63c4fcba57e354413c8d4d0c1a147c1a480730e3611647e5911d0a760ff46578d4b187605bc029820125620a340cb871f0f3a15e46a4851d01863032958c13d02554a5e03b838705ea))) (q (q (ReplayFast.packedGroup 6 0x3bc4068bf9189607860f0926688d700bc29e857908d605bc0298195051a3f3401785110302151c13c8efd1a3235ac1a492630c421e722b5c18117821c048798ca08a3300bc0c085190e022efc650451984f200bc0c085470ad619b428c92bf107e2efc655456b9ad62efc41f8cb88a8f09e42b084090cce18242b545199a821cd46b84345841e00bc0758d0319962f34014853d0baa14440c0911f0f4a1e9c7e686f701de316460283d3254e30cc0278f62841f03ac0c38197078a3484107867319d5083e07583450cda34b20cbc03b0b6612c4253925c830f06040cb4185830e0bdc0c382290a7a00bc2ea851103020bd4175820f179215a43d18f8d030a1bac653418583f60612107c18121f21e8c3d781870a7a00bc2ea8579041e16e40fb81fb0e062ef2107c181005e175487c818701961e8c3d7853d0af2083a235c3fd184d0a7e9248c4a841f08a417a82eb0b720ff47f081fb0e06309a0c3c02f0b66144407581811a060a7c60290f90f4a1e8c7e6818701aa2f320c3c0eb1a0600bc2888181030e083c86e8d2108d6100c7338c5288d73484681822905c60bac696833d085a2872107c06300ce43020c3c0eb1a0606041a28d2d101a151c629402f81d6061c681802f1a51078e3308d2c805f1474602802f08d634940f18ccb0a3234ac0c090f90f4a3f3462c83d3041e17fc69945198a322f3428e8c0503c6332c34186850bd2083c0638c3323b6105c3688d328a33147460281e301a2332a235c1e31996147460285fb19ca03445e64187a52e061c6a4851d03c6303466980d1067f0bdc5ea418787f6061c0f1833f03c61cd46b1433f9a7619b49618d5c85ef0ebc8f34197875e0a720c3c5af05ee061c66b85191f760cfa0c3c1871ab214748928c1501a22f720c3c18121f21e943d38fcd0dee0cfc0c38029005e2f6408b8c10830f0cfc0c08745030e13c429a8d5d08d634ec1d5871b032e4b2c63e4745807601045ec80cf18210cfe0c09221067e008463d45af81d605cc68885311f964a9217bc35303021a2425882f7094e127c0b985af0a3249dc87c8531249240947ea8d6704f22eb228cc35303021a2425882f7094e127c0b98cdb19ae14f4298911f204a174c671851919ce199c2b545af83021e947e685af19ae14745fe802f18b20f4c10785ff19cd16be3d18f8d02e616bc6ac8531249232dc87d83fd188116be3d28fcd0a2a06042ec85af14620eac1d787450a62083c81983d30052407a3a2cd3b080619b43a245af8f463e342d7870185ea0bac375cfe10e0516be17a82e305d6087c2d785ff03e232cc08b81fb030a2f622d7c181197e07ec0c289f1075e2fa219fc6890d0616ba107c6890d0645aa078c623146503be017929c81d74b0c07780eb08de4adc075846f01de0cfc1b88181041e03c43808a2b079600ec2a3866d0a7e317c2018753203644043758c808e0310b42178be10a8e317a078c0f101dd0d7e336835e81df03ac237833f06e2060425384ad1a1a4b0c6a6842d14560f2c07787990e02119463c8445147d1e666788d4d05c60bc462b828504ca280a380c06502662fb2077c42d0a3e11bc1b88181094e1a0c256854718ae00cc3ab87010f32119463c844501de18945c5479980761baa078c0f101d60d7e3398cf881e319b4075c0f101d60d7c3cc866f19d91e661af80eb01e21e6407884e913f12ece80d8bb293f30b8c17586830d0a1b44829860906791e663378cfc86bf0d7c19f8d511a6e34340c086870d0a1e6427886550882116c63c89f91ac22f524fcc05f030200a487447f38bee15623ccc35f067e35440788d371a1a03ac0c086890d0e05cc5f887990aba4b04286884508fe1fca3ccccf103020bac1788caf0f322f541e289f918f20ab4893479980c200a495785551a96322c61d87990de601ea3cccf8d20361e6486c87ad18f20a3422081371c812fc66788d0d0c3e0b8c178828521ce315a075c33f0d0e1a0c07592808e6b182406c40eb8d0a1cd428a851124d6341c68880eb1a391cd60c087350f46406c63592c31a2e2ecc6b08be0976714fc5d943d98962129c24f84ad03c60f6239acc6b0a7e1a1c3418c230302306a078c35f067e060439a827901e235346b5853f24d62fc43d18c1b8ad2174c06c8d6e97e320fc65c80610a7e1a147c6901b06ee110460e865881e31cd41af80f10f6a2f946b880d90c12212606a8ce28f6b06046b040f18e6a0cfc0c08c1b107e03c465787b518ca315a3dacbf11a1903c641f85d3030214fc3da8ca701e2308462540f18f6a20fc0a1884901e218245de80d5194120fe34386850aba0a8c32b47b584f249ac2e98181107e18242f98c2f189e42749578d1509e24aec3da8c5c989f060466392bb189e31963da84f1255d30be29f9168907f09e40c08685109220fc3d684410cb20a3461790d898371cd419f81810d0e1a1406c8849183614fc63986550cae110422d82a318de329c6258c65101a017c8954c738e6a03642ae8cbf0e6a060419f80d91092306c637c73504f203640308181220e20fe41f875e985f1c7c41fcfcd107d306e6868c5717e320343a9901b17e215747838cae97e31a1c34286550cae110415187ad195d21260c087b504ee050c27882c905464abc65f473586be0dc40c08687094e1a142568d071a8209e469f873518aa1ed427886552092) (ReplayFast.packedGroup 6 0x20ae28284f70b4e026c0a884ed15be1e6c41548bd8f522faa45cc5c724d92116216884491671acc1ab86da8daf08d436b48898a762142441c3050679166e2cd91f2910305442638f9c90d318a47cd434789920c4c8f9834710d121b618891ce90d31674300481d8d9616be2ce8b5c8a3f0c4c0b043578d0605442648f9c8207092c15f8323055900761ab8f9d103a16bc1a88d1b02a2007400581030a3d20761a88d1b02a2350c216881c8b5f0d5c7ce82e102a20ba42d781430682205242ec481053916be1a88d1b02a2147e630843310390d5e17882e3005e21741ab851f10d200bc64e83511a3a16bc6314869805e32741a98d3306a205040a1928f19fa098c14e847f1105147e144814305050d5e1ab86230d0621621abc3511a3a147c01782e305e221a4440828311120d5c1c3886c86af11041a88d1d005e32741a98d3309fe0d5c0c3875320361eb465f883f1ff611b2444c68511ba13fc28488d30caa4ab2441c685111213fc2848655255a220a436c3531a660d44009800b01064a3a434c02f193a0074005825704ce041c631485d86a2347429d8d45085a235242ac35506ae35b46b784b4908b10bc7344841916622e428284f706aa0d5c45e85a70b0a026c6b184b4901b12a427547f38fe6033c06a8de08fe736740698d768fab03140648d768f7f36140678dd68f6b054426184fa8f5f08d47de479b8f36231c2c5886c8f3716142c388688f33104414e453b882214ea235c46b1d891d1626884648a7714ec14e471d85ce0cf238dc2c50eb91b5e192902e8d03004c00580848c8f130c275462182c639ea29dc00b00260e1c042853a8c1b0c0c8f645e99d760e34762453b86a20d4c29d856b070e13fc27b856d06a20d4c29d856b0c0a1c722b5d23307220e6c1cb8f0c8a7714ec30686050ad617a2306c35106a61c722b5c35306a215ac2f8c389071e369a2f4c35306a236ba2d7c43304ce220229dc4f709fe0e1c29d835106a648dc2b68db88a7713dc27f838706a616bc1c4853a8b5f0d441a9838709fe13dc6d18da5071e15b46d3456b9b46151e1ca8db08a770e542b68db08a6f1904000452b89a612d2184c2c1061114662748f2889bf139426f8f9c89f71a1426a8f9c88d73b5c2248e6e87b30f1c481436389e213ec2d5435f80a20d7a1b0c5170ad10d7e013807a868b0c148fe42a385460cfe06a80cd1b010a8e70980c91b310a7e296869720bd09e6045833d060e1b4210bc3e90a5a0d9a0f0c57b2246169a0cbca510ace28ba0c3c03506c5061626092588303156c3df416f888a3212024ccfd0ce63552017c02f009214dc7f540f18cde0d7c69f40eb9a7619cc67a4033a53e3522017c0eb01e200bc019833f1a4900ce2959297179a0f1c3ea81971a5500be078802f01d606040198d031a4a0d2428d852b030a45bc13c8c531a5a20343a9816f1a6618142b7416f8a7615342a785531a5634bc65485790c1a05bc3cd418581d633ac4f68d21030a153c3358d2e830b03ac0c2852b005e1a24343868302e6143442c92ab10aa16142058846830b14ac0c086890d0e05cc0c288450a19061667582eb05e2153c2a98d2f16da32a2077c6830d0a016e3048a5a8067016c1fd80f1252e34340178181006609e407792bf22c503be6a68d0d0d061a1469b842d145629146aa86090676290c36b8585082e28da019c0290a364a5c0c08185195e014c0c38d37177641cc37a8d4d1f9a14d473380ef00661bfc6ec4187a52e0604175868505e20eac9418a3508b243c4516922d1aa219245064185a52e06040b987030abe492410885351876353402790731a6e0eac38d928280b74a5c078818105ea0bac3758cd300b632ba078c0eb030a03c468183fb1a2903c60c280f101d607840c38bcd19d61ed493f41e183c2061e0c3929883c309e40758bcd1a5a1ed495940f1830a03ac0788d2b03c203ac69580770ac2060410b83cb259a28c210bcd2b259a036469941e1805200bc07581810d121a142e985db1a66332c3f98ca924ea078467586691a5e15542e881f7201d0786075827901b24ad2078c185005e06040f0827907f6359407885d31ad203643368d3c81e31a0c10b8cb7177e19b43d28d3d1f9a0eac0789262842f437c1519160841f014c1b041e1830a083c1fd83ab0ac2060417582f119ee078438d885d055a31fc65b8a0d052649ea107c18507f634f43398cf683c3156c93c4185805e14440c085790baa14f40c2820f068a07846638bc1069200a410b85691f9a1e9c37b92cb18d20f64667866d08062eec14f8cde87b31a141d58459146a21048788a2d0f3a191c67141e1830a07841a2820f0a7a00bc2ea846b042e3f3428c83d9075617c21ecc02f0a2203ac0c081730a8e15a43d187a71f1a1bdc1ec8d170a6a49249529043194d0f662888181005203bc62c856b1a7e14d41ec456b830200a462c83d308062eec7b1804f053e30649538c42853f05cc29a8e67053d151e6748ced19f2100c7338c508a3300bc0c281e1041e11ac10b8fcd0a3219bc67489b319d914660c281e10cde1cd467e42178a7a17542888181042d11ae5e2866f25862f820f0c345041e14f401785d50af214440c085190f4a1e8c7e68f8d0f5e15ac13c854708d62f245f080ef101a2ea40f08bb08a8f4334381446b84f23f340178511030211ac3408ca71972)) (q (ReplayFast.packedGroup 6 0x1022144c02f193a145c1e983e91ac607242c64201805e327428b80cb017235141d2852f200a358c1e98201183e07240be87150f5616341fd8d6884034644065408d8a664922018c02f193a00c4343868302fe023412b8e1f1add032e14e8d1d019635541cc8be9017235140cfd0950091032e05c8d45033e2fa41fe8c31188e032c673419f8aa2347405c8d45005e327417182f100d2438c83a8c63051243246b740b980a235c425382eb05e212b423780b91a3a067c6428467088e185465f82b7052a2c3c1ca83971aaa0ed45f4419f81723474024819f072e401c5f4419f801601446b886671aaa15443448687033e210c286419f8a4e198c6b7416d8cce35c205cc0511ae20e9c3338d5480a30a740288d55257e35142ad80b90d121a1c03485ef17d214a41cb8d1c8173002c0288d55257e35142ad86890d0e02e45f483971a3a0496294812f081e47e205cc04900a2355495f8d450ab600bc64e82e305e20e9c83a90e11a3a35bc6318289108a430a028d0f1190a012495f8d4500a22fa48588cbf0a82017414e83951a3a0fec09d83fd1ad2358c62385790baa08043db4051a1e2321402492bf1a8a00bc64e802700a20e6c03d86f31f1a20fc77e8cbf051a446a024c04919fa02e46798d710cca20546b740b999fa1a0c3428d550cde49cc80b8d6e809304940b68d330c2a02e46aa804924e6115c6a240b9824a05d40b68d332492157c05c8cfd005e32743d48be9004e0bac17885270a5235bc68e83b30e321d644d98d451fee4944158416d801604940ba86890d0e05b46aa85530a9214320b6ccfd005e32743d48be9004e0e4c28b816d190a0d7c37a87130ff605fa0b6c125055649ca092c28d19fa00bc64e87a917d2009c175868505e232fc15782ad21e234cc86c871f0e461c4c37b83b3176e35bc6a287fb08b605fc89685171aa902e667e802f193a1ea45f4802705d61a1417880b9051a05b40cf8cbf055a04940398d3321b21c7c38983b31ade44b43fd90a51aa9067e05c87a917d21a24343806d00ea067c0cc8c471a6617bc2a48d55072602ec4f8454999fa00bc64e87a905c60bc42938529244635bc947826313fd05b617582f1055e01c415840b999fa129c25680b900ea01c46998c8502da35c42368c5a82db1a1c3428ee0817302e46b8816d1dfa34ca0b6c0b91ae232fc67e87a917d21a24342854b02da1c8c588917703ee32140358c470f8208046738d690aaa17dc2e8416d997e152c05c8d7119fa00bc64e87a917d2009c34386850dee2edc6a2816d1ade0ecc3888f8d162245dc642806b08b6311c32f82010aaa35a20b6c6830d0a405a05cccbf009a33f40178c9d0f522fa401382910a921c7c38983b31ade02e40398d3302da426205cccfd005e32743d48be9004e32fc02685490e3e1c4c1d98d6f0e461bdc1488c8506be05b46998381017105b67c8928e8173321465f804d005e3274013816d05ea0bac0378c4707f635a4113820110e62a5c08880b90dcd205634386830a4e18c23fdc02f193a1a0c12b82630b6235ba3f7c00b02ea1a24343838f0712355468e85530a5214323dac02f193a0e3c1c48d551a3a463c09d8c1f02fa358a3d4c7a900c60194623816319091ea667e802f193a0b8c24f82f12266021401c8c630502058413089648f3713c432a47378aaa4aba284c327206d13fe607916d0d450ef60058531077904160058105009513ee4c185891399137e3bc876e80171ea400584fb115e22243d487b510a2002c45086a502a21e6c27f85092316195443f8737113a19043148d6b09be3db23dac79b08fa21423d4c00b10291e6e00587fa8f27188c25d91ea8d03135435a453b8c4647aa290c22f063e2d6a0fcc32303f113de15f8e4886ab0c9411a8fb086a73da475781fb1dcd0d46360900a83f30afc1b240b3920a022a005c00b10a1020618f8520803b0c9411c833c80330c148af400b8a7613a4005401385ea1a02005c53b09c600743708581060e1a0c00c853b09ba3e7417483410a76002c24087ee80170164618801300160a740408145010502061a98351005a02cc3d4401d89ee142431884d300390066182815d0a7613dc2848019064a480485c84dd00390066040835300260d5400c84d303f11ace7d68792803b007442a408190a21054040450585863eaa276c49908d91396162808a87ff36b44198db686af145401a917c81571b047e1408187fe2224040850506ae214434287b509aa1394271800b003202ac3cd44e5898220ac1708fce86af0d5c1ff88890d6613b427288b3102913b634284ed1f39141604083570a0a13dc2d485ab07da3ee440a48338716371a1abc35701020ffc444850509ee20cc42886e1081a16aa3cdc50509ee16a41aa83510f3520ce28284f70b52423c342835506a2214426a84e30f373e741f8809b0f3623bc438858911990d5e1ff80810d0a136c2e7888106ae20cc42388371312216227dc7b510a102061ff888910a222e436384db064e1adc18184f70a121d54040847d233e4232040c3530026002c1a880810822138c14e84fb117b02cc45e48b989da138c27d484186064702415c4c109f51a0601781ec87ff13fc28285d1111213dc1ff885109d21044271840d0d021a0c7ce82e11f9e42cc56f84ec8d03138c27484ff09ee0d4c1a8884110563e74340856d1171) (ReplayFast.packedGroup 6 0x8a417a82eb043e00bc1718bbd17ba17640fd89f70bfe07b40c389d4819700c41fd80ef0d0e129c34184ad00d2064409e80cb027205142338385040213c40af82c50c65057e01880ef010e06440af413d8ba6036409e4191806203bc11482e31dfa08048af808882bf067c034822907f600bc25384ad032604f4065813908ce0e140c884f10e3e0ea4389811701724adc8bf8395191d032e03482e3093e33fc0af80cb11f61b3c48040cb85ea08a4171802f03d61a0c34286d1130617fc065419380d208a401782f505c6127c06c84e9028a17fc8298cff03da032c3e18982832301a41c283fd09e249bc1d48395256d04f62ec85db1a7a35641ca813b1a2902e625884a7093e12b429183951801020e01880ef04520a741558087005e0bd417580b9027a0e3c0c8821f01062f9465d8c9b1a82359c0a2828b03f613a452f4083806202e414e80ef010e08a4155813d071e06440288685032619640de845b25224a140328139007a020a0dec4a7095a119406c84e90ba617fc8f781bc832700c405c829d01de021c11482ab027a0e3c0c8805105c6064c06c84e90ba617fc829915f011206f65de8bdd030e08ca0c9c22905ea0bac10f838f252232ac0de88611a79064634384a70d0a12b42f980d91a823ebc8249108827b1a1c2538685095a34bc09e85f31f5e442406c9048827b078c654822905ea0bac10f88611a5502e601880ef04520a74155808724ea00bc17a82eb0d0a04f405c8193191a145c0f182b70be617fc10f8d2b1a5215e40fd8a6110be190c31e8190856f03643338d2083c700bc6468683038a070c6948c050bfe3f020c9c63b01de00c425384ad071e064c0de80d909d205140f141bd805e323c0e281bc85570b8c009816f0bfe0364942428b894e12b40e281bd01b213a40f1c5ff0912032c236806519fd06f6938928483270e2c1c7803101de021c05c85670cc2064c06c85f3046635940de8d14832712c4253849f095a4a1469f853306da034c29140b999520e2c65381bd2579021e0778031010e08a4380883f094e12b405c82a1053a11b42e3819302de2f945e68bb5071e11245e889e101b217fc0c340b9907e437c05c829d03270e4c2e38d2f037a078a05cd0df107e2f9405c813d8b8e06f42ab40b98d0a02e2077c03101de04f4650828b1782021e0c98139247a021a0c9c2ab011205140c9829c8557019c8a0428b85ea0bac14e83930dd6332a09ec28b178204f4667829587360a7209ec28b17820b8c2749053024a332c95f8ce3055604f48af829518d10aae671818d05d60bc4244845918d20adc14ac29514250a2e14e820105160aac8f78cce85571a0c1c783950cce19b46658cc719c6337c77e82bf20b90a2e2748ccf071e0e546658cc7051301a48a042018d061a14903905281df03bc01841c787fa30da0c9c193250906f634386832391067e01785170a2632620c9c4a7095a42c42338614830f00bc5dc81c517b1032e0178187019632520c3c1c5038630420b7c02f05ea0b8c0f590c5002505b6031905681a3176c28d8035038a17b2065c1c717e9014601880498c0a15d2018c16d019635540188d33094e1a14256804900a203446a2839117d21aa424b85750836118c23a8b9881a3032c6aa80311a6605b40288529094e1a1425691371ae20344642846d0892293a028c02f193a0bd417186851a3a0e246a28c310f66339c0f68d63038a27a2024c16d019635540188d330092129c25680510a9e33cc0b782a5037a1192028c16d019635540188d330092129c256805108c611b40cf80d1a21a2fa4618918f19ce034460f4051809200c469980cb1aaa05b40c38d71032601446a282eb05e2190c50882b70aa606f62b9819f85164a3a028cc851ae20bac17887ef00a1064e0b680cb1aaa00c46998049214632fc32190d90e3e1c4c0c98d4507221ed45f44193a1fe01220c3c0cb1aaa00c46998049088205bc6b884430892351487f8c8482df1a1c342854f0ca905b6342816f088205b465f92c1255a28d20b6c00b019635540c38d690a9a05bc22080311a6600bc64e86890d0e1a0c3428843146628d483a850d1ade143c2948d1d02da1c7c86c828d0c92197c6b84187819635540188d33030e06f464941878b66063417a82eb19ce087c277416f819635540188d33009228b40c38d690a86067c3b2872502de32fc0308193210a339c0dec1f70d0a181c390416f894e12b40b7419f8f5a0ddc65f805f214632120c3c00b145a032c6aa80311a6601240178c9d0d121a1c2538683095a15344218a3320ea14346b7850f0a5234740b6875f0f5a32fc0b7d0a3107e11b20b6c0351f9a1c4c0c3862b02fd032e0cf8d4502da00c4699819f1a8a0e3c0248685107e32fc95784f10196196414682a502de422a065c0311a6606f46b4819f1a8a0e3c0178c9d0a7e012425384ad088211943d690070196009c5f441bd806234cc0cf8d450d0e129c34284ad037a32fc81a819f02da35120dec16d071e1cda0cfc1bd033e2fa20dec0311a6604961c9829c819700bc64e86890d061d7c3b187130f4e1e541b081bd0ba617542d48d62817328d43218a0c80a332fc15b8295142100c600586890d0e032c0188d550aa20492018c0b91a8a032c0178c9d0a2e080463180310e2a1eac0288d7107f635a415583eb0512307a155c56122a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaae14982e3068620c417584f905261a0c28386cf0b520bc420682aa85e313e428586830c66088c6ae42eb85260b8c3418c39056f0b143f842b189f2142c31842ab855623ac2c488c88557162c2c388c4852705dc0bc828f20de0be2147c30510090a2e28384f91ee60c3c2d3923884cf209c2c3880884c71f543df425f87f611a2119c1510d060c4c7d142239072189442b417f8c9e05fa05ec3290362088c0a8830f05f2094412980bd013e028c00f421f813a261a10bd0df06a9083e2f88da2815b003400180ac8403045415d864506323e4a0fdc24b0b31078e12582c10509071e33e84bb0dc906f61ee8495086d06ce23b835b097210fa0d1c62923d5067e02d86b68327193c32580528323097c34a40a9879e0c4c2d28f9f0152102c0e98fbe830f0dec7f340bd836208747d083bd03d5025e0d8809f017a025a0c0c4d50d8e0c9c35b417f89b21ad20bec4c3244d05be149828f1d4d057e03f807d003d002e047803f0015016e2aa8fcf0af6016a09ec043181e0dbc29986a28017002c7c040f7801603da09dc00b19b9045e005862e8217002c6ab40f1801616f2077c00b18cd03ae005842a81b3002c2b840d180161642065c00b0b25031e005862c8173002c57140b5801606ca046c00b0d41016e005810a80a7002c286401f8016007a01ac6d1037100c601880350e6a00c401a84e900b60b8c17592c480a312ec8e3403580a2016c344805302ea00d467d92a30302031a041d1590562068201ac08300a605d4028805b006200bc05a8c8f1a0e031c92480350dea33ec8788c7506be02345e84035805e323c01a85170d063f343898ba5187a05fc077852d1a7607142c4858b0172333a05ac05300a2016c05a80c78d0e129c34284ad206a33ea05cc60916d502d6028805b005e02d43398c88816b014c041805100b600c405a8175249219cc6748609006a02e4287868316d6156467b853d0cda447c8be8cf90f4a14b43898cf50b1630f205cc5d30ab233dc2ea866d19ea14b467c40b58e02014a041c05b00a2014c041861f2545020e0ba808319da4a2467c8395249214cc67440838ce6020a046c61521be02240909245225d020e046808302ea00bc6478d3f016a4a142af924907f614b469e8d3b0a7a17542bc80c70f621c4c0be90870171031e03385b903ee068a05ac00b02ea1a2434385330a1a157467d408d82ea0e6c1c983991a7e34840468d06810705d45e88be1071e0e545e6808d1791014e028805b005e0bd417182f1016a014c06380cb010603645dc8bd117c20e545e48533231a085c1b6828117622f645d481f301a1036601782f509620b8c253849f05e212b41cd8399191e34fc6838533231a085c1b6828118aa34ec0f9852301a309840e489d6819733b41cd8bc4818f2ef41cd8caa810700bc17882e30c3e0a0c17580c717722f44131838f01062f3487882ad176a0a3c4fd40c7805e0bc4171861f05060e6c1c98c8f1a42009c07783b301961c448788f8d21a231d2029c0c700a2016c01780b50d0a1a0c01882e305d60bc467d92a301a2014c94640d1a31a0a0482e40538ba600bc0298673199e323c6558d070a8203442ff80ea80a733ec0178ced1912330c5e28ca319d2145c107854100a630a406881f719ee179c07540c78062182401886830d0a1b44028805b005e02d451880c70d0628cc34482e305e21034514858501d6169c8d3852d050603c406c40c780b600bc17182f1050227fc0af80c6816b014402d802f05c61a0c1788117016a3cc414085b0816b04ec09e8ced195631d4868871f0e2602d462a918d053a4a140b181c6827b19cc09e802f05e20b8c140815f8d0616c209ed18d10ce33a209dc02f191219cc647411780b64a8c02840ef99da098c69f40cb85e20bac1578ced1956344c6a0408397ca2f1417582f101962ef2028c051010503663418cf90ee633b467483971789031e01780c7191232641328c48818f40b4131826718a1021e29285f90b51020e02d80310106021c68680c70539021e0178cf105c60bc406c924f010d03660178c9104c609846a6918d18ad031e0638d2505c60bac1c492c71a6d032e1578d12810f334c0178c9102de275c0e281c3010d031e17582f101961c0406382ae819733c486f80c7195e35441488cd305ea0bac0c680cb0be6352c10f92d0819733c406c92c8818f1a1c175868505e243c42ad82ad0cad020e0188083053a2f540658d2517aa0e4439a8d3681070224018805b005e0b8c1788609010601a406c80ef018e0a0407e808481df01a40178c9119e209845548c56818f34dc171849f16c604cc62b815d018e3434217898e8107182406c8d25005e324467882e3093e0bc469b808302660a0462b815d04c2031c6868389085e2b72063c02f19220bd4171803d02760da46a483eb181a07cc0e4897a810734dc692802f192233c417184a705d60bc42568c7908ca052c14e844500720e248978d0d055a32bc8c6828f050635341318ac480b700c4028808300b634940778bd5018e018c04481451a6e0a741c491411a19031e61d80ef17aa031c09c911c818f03bc0448bd480b700c4341868500b6020c028803101de2f541fe8c3b022e334c0638c0c81df1a0c34280d500b6334a065c0c92535021e60690c51a91020e07780d5010600c4077808707f604f4065829c827b) (ReplayFast.packedGroup 6 0x11f43ff84b1085611bc1a4834f09de12e4280877b086e03a48d783d710511406258842b08fa0d241a6877107ba02648d187ec89df12e4258842b08de0d241a7834d0dc206142c0861f09dd0f5e1a4834f07ad12c6215847d0ff1125e1a4834f069a12f428d442b89a2103421584c309d6125c89a851f0d8e03a425888cb119e133c22c88c08963468c04c86cf06920d3c1a684b10cfa12f41ee876b0a8214042914541897a104414e85850a8112c6208829d096223b224bc40d112e10ac3fc918b10fa10544538543115212f424b4543914e10ac3fc918b10fa104444a84c3081a0d241a58fb90626226c09e862908ee3c2c78b856706fe3cec789449785fa125a215c81309a210342158411102e206420a88250a8216042c286e1105115062b3834906960d341ed876f0eda1da43dd839f01aa3c22291c6cf0d8e23ca28fc4c10d9a13aa28dc5850fb510ae25b84eb08561b34409442b885620a228bc56706920d2c1ce45138d7e3eca287c031096914368028f6724ad129e23a84a68a0f1304283450b88ee0a72283c6c909d51406267874889f30da41b38003248512c646c856706920d2c25c847709620e743b4876e89ef0d241a7834d097211c4277c3db09be10d2258c349069a0f6c1ee858901323dc443744a7869e0d2c32089b509961e0a24bc349069a16148f08bd6891f092c1608bae89131b3c93244598cfa0d241a7834d0976188c8cb443b8ca211a2215c4bd1031102644f88d10d8e0f0426788e287df1b1c27543e987d20e3a1e0c4bb07810fa67e387e50fd50f5e31184bb08690f061a4834f069a19f431191b50f190ef6180903e876710ec247843e8753136c2e143a783b602ba1a8c1b105ba09440f683510082007a1c6c3a71e460e3479c43a787320e4c78843a58b3a1af48f9438f891e1234320844a86db17843de86aa86c301bc81c435f89821a8a17ac03d07821c12147c4c1186a3f3c34d82db061a14cc32e919485170c4c912426785ca3e9a0cfc57b0af90026004819e80170024005415f8012057a0c9c0090325016e004805a817b002405e42238012440a07bc00901ed04ee004813a840f00244d741c380120bd2085c009021503c600480f081df002407740d180120342065c0090195031e00480c68173002405c40d980120362046c0090119014e0048052803f002400f4017a1761a7a008c31f1f0d002641e884d002e0044420885b0012140427c850b0fe2201400c918b0516195c319822310761b3c4ed41798356081a0bbc5871efd005e00b8415109905d68de87ea802f005c45280171046005c00488eb11ca070c40091af01d205dc47884c302ea05e48c588d7110e12ec31291bf0fa21f5c7bc87791f36237c268847d09d6478c2fe833b066a481444941c38012005c47585070a0213e428582fd1046221c473918b100105de0a8830502ed005e41e828f109a070c00b800909f2141c11a85a906be0544133809a8387005c283850109f2142c353836101760db40e186c7188a05da0e1c5070a02174405d81c51f4605440e18c3e86db02ec28584f90a0e140435383d702ee3e8c2e888e90b6e31021b0c879101e05441afcfa3038b104401840178a16140419283270646071419a801686af17fc080c6970201039e12880e686ab140c2d543538b1641e21a8c2371f410c6e189923a86330b0c32c41178652045a145c00905150b8e1c885f083930c8c27b401385c6004a0dfc1c9037d0bd63418cb485370ca414d42d385a63fd214cc31705310bc61839212822f40f408b40f7861603da126c2ef04990bae17d868e859f0b3c828419f89b20c1c19386c1033e0d4215bc251023237b20bbc17702f21a14158c32705f10a4e341917284670cb417c41c58a0e140419390468183091c2f2401790b620d441d85b70cae3daa004c0170012228a00bc009002e030441086cb24a60c1c26485af1805030600480c104660c948b385070a020c9c2e884f90a1621e40dc88e711d202ec19a822f0b6e385a060c0091041006e31480c08013201411980090d921b3435f88a51156006c8c5829310f6226431484cf038a0ca444582bb16260aae2b38798838b141c280887522ce17440e280bb1c9d006e00486cd0fed002600488050626130400b8b61081a1802004c8050dba1304004801b055646bc04587c923b10aae40282ab0db90a4e27c850b05250aae27c850b0fee0a4e8c58636838b229443a85b71155070e40788230b6e20b20b9c4a1101905be26a91b6826f1afc36e40878992147a008c087064e216c00882b70a16021c19383230a02195c0e1801105b605e40b982830502071428084f902ea190c75b816f1ce61fc409b8eb3011615bc36582b0838b05cc04382db002205e41418325106a20c411688531a8e0ac20e1c087064620ea060c64306a50046043832710b6071404383250022005c06081c3064613e4285829310ca08ac05d86371c310a4e2858087064e0c8c2808657038a0c940088017018202ec149822b10610a4e3218e1a838b021c19288348387070c431862910d5070e11180870c3e06141928323064e23a44488879110a0bec26781ab0635021e27c850b05261a1434182e305d618cc41882ab06861b442e9822300620e1c341850702ea05cc64c8cb919be070c0e28c191aba47dc04383d307de353468b854106ad)) (q (ReplayFast.packedGroup 6 0xf488c45cb82a6400a119c685036208ca0b0c30f003e028c0b043d7861e028c05a816181f205821a6c5951ea60c6a085c4c9061e042c2e5831b092e0d341eb45e586fa0f2a2e3d06515b2188c56845c589363fe221cc6530c9a17ba104c2090dd20f2a1ffc623087109c60178270871b0e341ff45c389463f9a2dec09f0b23047c2c840a3813e028a2dcc5a30c6d16be12882928b532cf459a91cd159d169623f8c968b3b08ec6a34599a42203bc36b4593870211a22c8c11b003d163608d80f3029515c623f85708aff02d417c4571803e057c8f245578aae0b342bc86dd143e13245ae85711f2a29242bf8583881a464a2bfca1f059a15c42bc8a491fa615f65b0808b09a6050c28f43559806024417c81fd1c9a0c6c27a83548af30b3450f86cd149115c62b8841512a915c616684c9143e1f0c18385790ae22d7436e852d01663ab41648323068608f47d984c902a21a0c1458c030b5602442bd910e8af30b3450f83070ae22d841a1808b06463ab41644571859a287c36689548acb003c0018106890b00e4242443d887a0c6a280c5010e45028e051801e83a302742c481d08aa7185c0718428892f168c2ca8052875315942c185e2859b29341668a490752287c24b855307ba25c22a9c2cd0ae20ea652482cd1216287c1d489711f5615048d780d90aa616c409f80cd01aa02fc6c443a9859a155c1d445739736190c58f457193c208c452545599422190c52743a993e608bc525432d83621a1419685c505f23ec41d482a9855218648334555835616dc05d8010859b0b34526448980ca04c2166ca49081a25c45248555059a242c8c58553235e03cc07c830507ba468c8c584c302a20c9426980ef08223d9c0188575091202bc0db809305f212d430d8428891316c411a8fab0dae3b647608143027e185414e8395246d0b36524840d1492155416685591316272c4dc80bb09111566524890b0aaa462c2d891af01f2462c2a98559082a10441b485710ae62dec5c48b6708ee0d6c28cc5191e2d15ce2678573155e2d642db856706d915ce2c2852123a6159c553457196fa2bd45cd8b6905fa159c5ed448985a210544e442cd864e124421b85b3131626e405d82cd1312272424489808ab312ec25e8b708aab15542abc415149110f630f843c8aab26a44858a49081a462c5a48ad3166e0bf45ed856708222caa2a9c6250c462baa2a6c2db18e1152e1878d388a9302947e24543836217cc2ff8c0703da13c40c44541846a1c6a0efd217139507560ea81df05f114be3158f888a4b03ec0a5452381f2028c934451b8d0e3fba0b2c1650f1d145e0b2879c8a03059437340a7814e03ba1f0c58507c113de0d5822b03a10b462db82cd8b0a08bc80685df05a20b347c144b185fe2f8a253cf67200a431a24bc9f30456278222cc1bb05f110de8d784c302a21a1426a849103020fd490784b481570c9c055435181a20d42215c4c910391026363863887bb1b3c1a243db8a660d9a1ebc4250c390f0636d81b8871f0e0405243618a9e0d2c2b7434f87d605f20e9c07d014a3ee2065c68302a213241e784b5084e1094189837b06fe0e0406581d3014a021c7df80fb0a5a18da052c0a1014a007a1a6c6af00b50d2e293852506350d261c08fe6851f06ac008416582ca213a0bec313099204f4043804702d20dbc297831a82cb0a3c1eb841106c20594471881f06960e3a0b2c3c106c20a3c2538165105e130c8d19135013203a42918349069e0d342154165851e0f5c208816502fa0d2e5b7848682fb0a3c04684a70822205c414840d19622064412858509ee18ac408873d0fd90596147808d092213541e08409069605f42758829097e19f465884010afe20644128e3302ca125a1e0c3610812129c208846f071e11c445f817d102d0e3e1b0840907ae238c0be881e86c310341c78437094e10441b0845907b622c440c847109860f021edc38f086e132c33f8409051e0d241a68541092e1dac1ed83dd0b02162c04c91a3104a202c181823b01da499222cc28f06920d344658829234602641ee85410ed50d8621b84a708220d84238829c86c30a3c0c2861f094e0d241a7836108690e3e21b828f094e0d241a584b7097212ec22c840d1032232c89a818501d2187c1d987750efa0e3a22cc4a7097612e4204841108e222ec40b8fb3116110de33f84a707ae207c2678459097210da22cc3d7051e468c04c8349069e0d343c5877107ba10de20688c288130f5c204881f081210dc14786cd094e104440b882908e212ec2584437851e1b1c4174409851e129c261913501d210dc20484cd08b1102621b84a707ae104420488b6886f0a3c36386cd07ae1044470851b11e9102623b840887830a3c2538349069e44d4074843706c315043ba428f851e22b41908500851f129c1eb889f082222542388349069e0d2c1a683c111521afc14784cd082a18e420688a710ee225c2b38517017612e43b386e51a02342c1b08c2c8783129c1eb889f0822225423884cd078115061a7834d0cfe132c3a444a7894e226a291c40d119d129e40d84a707ae104446d86c716de121c0be44a787ae234420884a71169146e45d84a78642129a280c3d7113e1044253889489df134c28f44df8ace19d2258c67f069e0d2c1a684cb0c8243f2215c4b907ba137c21b43d7885611f420687fd0856) (ReplayFast.packedGroup 6 0x41c063895d12a216b431c835b1e4d031e26886470986054434186e1018e11540cf4071853a46bc8d1803f01320c1426181510d9a00c40b2803381d200fc04c830502a209b404f8071129e09340194071897a0d6c0c984770c4616141d987750ef23de43eb85fd23c61d4431d8931125a07240fc807101ed09b6136894f122e159c11882ff17b509b61ad819306a6161448d416581d225744a8880302ca159c31c81e9124e09361928fab036248620f4c5b7045e0db20f3c43712a6257c8d18099002613440f38411053a129c1f0826d0c8e2b7c49480bb045e093456f8305235e468c370818516c207a40458e1121221012136d1a3013210dc366824d92c216140c941e7886e257c4a991a301320c14261801309a22fec601891f0126162411881e70c8e11bc23d829d07c2159c643876f0eda1da43dd839d23f617720f3c43712be247c2c491a301321b344b081930f3104ae265864123e23f248df4013882a15ec0098947059a250c09588fd235e03a40ebc3210f2504ae0098949086e23f206fc62505fa05d2009c01311ed00ce16f89228027130c00984d3060e13aa009d1af01d210dc2bd82cd0b2a004c4a7895d064212e429d40138af6130c8d191af086e134c019803f060a054406f81d7002604ac1928fab036209b4332412b83ae0b3421b91af01d2165432081e71eea196409580010b0a24cc4938115045e39ca0f3c1d7235e14c42b282cd060a349c20884e9053a11d415141d7a3460b3421b91af01d2165401f8305066a075c0f3824d02a207141de424d8c821964290800083cf093408340df8af6130c8d191af086e134c01981dd03ce0b340748595007e0c140a8864101be0c947d5824d020e028c075862f04ea3814888884917c909360e285f081bf15ec1668437235e03a42ca86410986468c269803303ba079c60780df1eea196420884e9053a11d48d98ed7045e248a06fc4d3234646bc01f8099060a130c0a8810701c2037c0e284b505f20f3418a89b50fc61db413e891080670b340748595007e0c140a885ad180648fc0488093020e0934019863907fe2572019c0331eea196429b4033866a0cec5f982f904e20a0c3188cf522ca149c32a80328b2b257c4b08953097a16143118d231f3515ee269851f060f104424341a5a3460614370852d0d9a1304183868318060d8c2d580910126140c2bd81a48a43161448844df9ef625121ffc4bd06421fac15587e3122e1ddc34d43df88460ffa1d0c32105571acc4da410b82160a4e20a890c82172434155893b126a23ec7b8809907be042c49f893b126a23ec208829d126e1a0c19087f509860c3c0ae80e91ee202640a884b908ee0d6c1d081650b020d7c30f83b30eea3de491585fd124218ec3168f970525042e49a88fb1ee2026449d810b07bf24f42c28411053a24dc0c9c4bd0c46321c3a7868c8217135434284c3061e05747b881510f3e1afc20891f3090e168c2ca810b0bda11540c9919d08d90e864da87df0a410de63f5864108ea1f9437784de82cb159c1ad847707be1dac3b78f790ed21de42fe86ab073a0e841d9863f0c7a16d402a862706f20592155c90d0b3224ec49a891504620bfc1558bda8d37188c7cd4599920e243449e893b11f63ee404c891504621624208829d1e121eec3b68c87126d124e1ad84771d8613a475d42cb8972068a149cfd324620ca4165869a84df3eac0d8832505263ee49188fd301be09bc2cc80a285bf12f42c282d1018a124a0dbc2df036e300a35acbdf044d148623990ea834b06948d1815109a612d4323923f189a486c21441a582a20c941a1834121262fec0d28226891b148424684928d4f3c140f945af83620ca42d7420fa48e15ac10744519b363af41cb8ed0886f1b1c0c084d509221a140a884c3086e191c1fa8450865b08dc19646a1836e1a3a142c2ed05be0a12167c2cf23011a6e82c9121020d1a562c48b508d1f0ca481f419d833a0882332c5f1020d031e26491f306c6031a082c02f020918be15f862e8c3b16c476f437f9fa61a0c182815106460ef42f8917881e31a0c26b861d0c2612d406380f106fe128a32fc58913a519762c58ba28c9b132400446398b0a162448e43e192820d6c4a941d18462074213ec4bd07c109c613e82708a4b0b142924179845a05e21dec323077918be11a875c837f19f40df426d802609b20e1c3130385031e18680c70d3d18b6321892e83172a242c28a8a808b0114551823114b90116117822b14e101060c580450082021a30ec4d723891866192823503620d247f382171abd04160d881048aef01642bb921e8c2f1c5c7a1457f870615fa2b6c34b0ad9097e12f846882ff16440bf4405812a415c0f5435189ae10142f7410583320d4408282f8817b08d436b81990179181e02c897d0aef16044f5435184a6066c1a8443b824210ea233c4f50aed097e21286568247135c666865104bd039e09180e685ab11a4212904e83e30b540f841b585f206d41c18466830f12bc0c34601807a4132252c23503620c0c1f187ae87e3126425283f08bef13c48ab4407895e06d210bc407042d17c60a986ec8a632f9c8fa8106895b07c429881ea836b12b48a382f8830f10948a381b500a505fe23f81868217042c36e91f302fe165406345ef8b9603ba09dc4c5027517b6188849b084a1a7c2dc8fce8bcf))) (q (q (ReplayFast.packedGroup 6 0x290206bc0330996035c089841b01f905f6364859a81fb00cc26580d702263dcc33f8b4d154229bc19083131f723df41158b4101321fac30f847301fa1f8c39482ce82273dcc2068045154229bc2aa8b4a81af00cc06b817d082a3f4c0748b3923d22d0206bc03304ae074406b8b3d0d4a2d142088b31094e0d6c36985b10b8e3ca206bcfb91fa603a406b41119c9a0cba06bc09909960c8406b8111017648ac3f4870f02d6044c0d742558972140a0d7c32101ae04440b8c41100f1044654e82cb153d01e605d85b70d5a01e206bcb3b05962d0a03cc0bb0642132c91585b7045e1f9c3f48011053a1bec39986f10e1e05c40d780d7040a17840b5807920da044428041d1899619fc5a68b3915422d2c1908fd303a208bc5a080e90fc61fa45ad842309721ddc37e858107aa10f20e8d22b169500ce01981d104aa29647b99253081a2e441c683a5847a006212acf73060a09540e6801904fa467a12ac32724a6157a0e8c03303a210345a641d1806607442068b4e83a3144c51041cd886e2aec5c78b21038702ec08341bd9fa603cc91886dd099247643e482f116c2022a05cc6dd23e614b4264815109aa42dc7a986370386184c1fa8680806700cc05c81bd03a232c40e641d1860a05443418fb91fa648c436580af0dba467c04881fd05f20c9c20a8a54837b02e40be8fb9246248fc0578091012606f420a8b4e837b10540de8b40817302e4306842b039b10545d040b9817205f620a8b4c81732aac1d28b4e8067095c05c817d039a00cc0e88b96806700cc1788b90839b095c0e685ad03a22e845458abf170e2e8c8d18589017610446268f67053a0d6c71741d18b5a10dc8358b8115762a142d89089017602747018c4d1c95073612b8fd301d200cc1788b9f17062af454384b905f606ac0e8872b0ef221a2019c6c1006505f605c817d168a2d040e68b4682fb02e411f804504ae05f42d68b3d14e614ec2e3861c82fb08fc0228fb9246205f4145923f015e02440498255154a2d3c59f841101762ccc1ad8e1084ab06f40e6c6bf006506f618984c90d0611040a884db04aa12d419581cc8173095c05c8137037a2e5c21b8b8e837b3f4c26491b117221b345b091d6826f2d045a28b47082205f409b8b28817302e40de8471092e10dc0df8b26892f06fc59044719fa646c41c686cd0af90e360df8b22837b06f4529843714b106f68d88ae114a902e605c81bd037e2c2a0decfd301d23ee404c817d04ae133412a8411053a11c409b8b0d154a148459f8115017612e41ad816b037a1c2209bc4d3082213247e981510d7e1e7c09b91f3028242dc79d849723120e3212ac1bf161102e6187825701722d3459e91a108222cc47b385c70b620d6c23885188173288405c8a26841f0f5434641618d9605820cdc1b7053503de00c82c3056603dc744416189e60b142ce4105841e4532017c15101f60b048ad802f0d1d034611b81b10652146c2d5819b020a03440f640bd846a006204bc09709921a0c12a8161017e02f451345cd81de170680085cf05530aa4133459589ae170c2e6825e89e7499411d82e70b29077e27981de8b6b08bc11889d48b5f0b0c77d45ab846e3ec20c1c6350306056a2d1c59112d6007a2d0c6410c8a2c322ccc67f230d165e1ad829c82ff109c0bf443f897610fa1ffc2c107fd07e67b381f887bf12ec1ef42a9a5820aa212ac1530b5d039607282548a8708dc2a1459586221a72154c2ed0551005e34380168af7057c7c5801e8ad7083c14e43d187a2427a2b2ccc91f8a02842b8455f8d823ed20f3c38103cd0e3e1c78fc48017002c0a741bf8c520aec0df45478c52466229dc58b0d2906f63b68777037914de2c38b86887f18ac8e6902b087d1486190831d15490a3e118828e8a070c7c0d144f38c8219144d1448382be120a0bbc2ff02ed11ee7e4844c88cb1f1c348418b831629e2202c62313350ffe1258d5b00e2055435043e1a43a45c491f90930261042e27884f302150ef63208a1885c7135c1e785ee841f491c107856b05c6151a0cec5c10339097e12f8464874f0454741439d8d0a136c86741bb8a0606ea005c00b02990c3638182b2851f16dc14741d59f2a127c07d8151058a0c04191824b003207548ad40878582092c186815101f6021c8a28281215202441d3437f8582048432982b30abe11a21a9c5b31a3d020e041810284ab186c12a43078c46263a141cfa9245e09f6362823c84eb03a43c9425b9ee629920e6c51b0851059617d831d02c906fe10087430cf1046608c912083230bf433e87d3032105960d585870cfa073412c81bf02c9073633e920304b640ec0e6426d85ba44ea003c007000604c2126c04706d508b604182ac83f31d2c35341e988461e0422641e789ae164423641dd940a091c5094165845a485209dc33b0371042e2d0813a80830c4c26491ff0081041e2269009128903f632091bb19b103de85b90ec81eb165c31b40c78582092c841407181ea03f400f403389923e548f991930db9004e486810b082a004c47b4011845e0042009c90703ce46bc8d184c300261104208829d00e2031c14e80310065031e0638adf01ee2574493856703d103de26884c30c8e10dc8d791a302a21a0c370818516c211540ee808b06fe3ab48488fdd21ae17b423640c78986104425391af234600fc1828bfb247e) (ReplayFast.packedGroup 6 0x1b3c26586410176108c23985fd15fa1f943f385b71f8e1ccc102844b00c205c2054c6cd082a10340de4045808a021c008918b158202ec0838ad0808b021c00880450152130c8c58adb063a26d43f187d301ee298c7db8ad081ef0c3c0ae827515a102a602280870022462c56d8ad9099a02ec0548a63045606ac20a8f4b15ad02a67dc809923160364555804d02e22b5a022c0a9010e462c0088045081a2b3a022d18b008a26245314045897a462c05c84c308820c3c06c8f7102ba003c2e38ad101d201147cd8ad70ef216143eb868c8153021c8c580b900222b62043c011010e2a447ef8abb156a188c239867d1f2a12dc8b88ab1243a02642668aa101ee2a640f4844d0efe3f6c3e9820e810f021c18e80a902d62e4458c89b50176137a0b5c16b0153021c00880a90d1628841828019233e1b4411d80c715f62bb48448a6709760bfc0ba40a9822a02a407bc1d5018d02a608a8305233e0064114831d08822be457d8aed0c8226d426680bb0d961f943f38af71f8e1ccc2db91f102f208140868a67031a03da043ca410022021c0b6819101520c9c141419183862b1a0b6c087002205b40c8801904fa16ba0c8ca6f15aa08ac0d5862318d905b60088115003216bc3c8823c822b2d347ef8ad4810f0044043811502d7070c50941158d160cac502830f01f6092c16081e3184a0abc8b28c2b06c9021e008808723622be40ea81cc810f021c054c1c31611021e0088b4d15aa02a404340fda4c2161c2c28a7481af2c5c4c48a6a80f71b4c2d885c71ed901e61c3807a80673ee418984c902a20d52008c033082a0042022c68509aa1b0c19586b90b3e0fd4906919a80670044022825700661a2c2d8908901fa0c14220811502d601e411490ef0cb2429c06b416b956a26c458c4079897605ac03c8107153101e66588a5500f2284a0b5c0bb1962037c55e4115860a0bf419180190586467c11486c5022a1f448e68a40822b133433e87071ef21cbc08a831d017605ac08682d30e8e06ac4da8a86822b1fac55e40fd8d161104306823b211216c400c8659214e3b9c06bc0cd01a603547288e0702da374203cc31d05fa19f408a82470c92251435687090e1a1c2c16c87330e8207fc14c404580660bf43128045169e05d425d8b40808b00cc0228b410c4a2a84537822b035616fc59c84c7063a02ec26684bb08e6041c584832b00f21c24398816b040604340c680fd098e057416e826d055a18ec15c846480f311cc25d84230356189417e867d0e521ddc0c89181038e3e6c21a858104ba0f341ac82a703950116019801116823dcc59c84730976473420987d7165a1de42a340118022035c0228033081a46bc074843705fa01e40d481af155901e60728ab8808b27bc008c0d7008a10dc18e803300f200440d48b9514fa0aac2068b74802300cc03c91af01e603a48d18099086e0044052804d01ca05c454081ab0c4a3e62089c1ab0f9500468d780e90176133417e80e5022616dc2e4801114ea0b5c0404079886e0bf47b9807903522e545ba81af8c4a12f40ba41a981fa46ba03cc0d9009a468c04f8f73235e03cc07c80e9013202ec26682fd01ca044c2db85c90d5a01e458a8481058615ea089c22f086e2de45ed856708222d92022c0bb01ae00cc345825703521b4c089823f008a130c34585c70b62386420691d9189a431c6f18141019e3682089c31d09860c3c0ae80e902262d4c3c98b4282273dcc0898b4705be2cd20d4c0bb01ae00cc34582570b8e16c40d48045047e3864208829d081a06bc25383fd1daa3b041c48eca835f171c2d88e19098610345fd84e9080215320d4c2fd1ee6044c5a18b35045e2f6c2b384111651044e261830f02ba03f607480e481af27d4019868b037200d405d80d681cb108c239805081af00cc34586db057a0c9c07e830504ae11040a883a501ae131c7e2839d226a039407982f9037610a206bc25700661a2c36d85b1060a189483580d70b5a1f443eb8e4b0e0e1de45fd8c4d128a12dc9348b1901d23e6a07ec31d099a3dcc06b87d10fae1f74383872f0ef225140b5810d14260064114830505fa19f4220815105860b4c3a681a905f2094407e80e9148211cc1ef40fda4d2052c0a3809f0905035e3a891cd097a2dca05cc6bf017100ce01980d701fa044c20a8a528227044c20a89f4822710547e980f3060a1b2c8cf84411f72494c215909302621b2c929842b09920c145fd919f01761a942208b1d0cb2382408a8a1281fb03f420680d701fa00cc4fa84c7226a03a47b984cb0176044c18f864108e618a40d187eb07d21f8c3f287770dde0ecc33a838b217903f606b803301fa46bc07481af03a22adc8f48ab283a300cc06b80fd035e46bc0748305017609548cf81d1172644e458d4255817600cc06b80fd035e46bc07991a30132130c182815104aa300c5fd8093051e2e4c53f8b770b121232147c2570b62110432084730c5239446218e3f241a439212ad1af01d2468c04c80d9009a07440b88b9283a30c7c31491eb097228f20d7c2570d9a06f207ec03314a63f4c07480f301fa2ac48f48ab481fb3f4c07480bb01fa132c089825516fe0a3c53b4113971a0a3c53d40fd81760c7c7e980e91f720264051804d01fa2dcc5bf85b700f248ac23981bf03460e1c3f383e90e664264117820481fb0c7c7e980e90596)) (q (ReplayFast.packedGroup 6 0x39603a80df0022155c2918f7301c903d608f814100d2057424d84ec81cb003423f846f03ce126c89a80e914a628e45028a41145e0d6c21f401b8be6295450989f5140a006c52040df8022155c03a8fb91fa603cc05185a5018310ac5ab407b80ea3dcc0088557064e1834060841f08fe169403d8fd8818300442ab84d9064e1aec00c82c302420acc84085a5083d025e2a5830f02ba05642de85c480f70c3c24d842707ae101a03aca2101b2152c007807b01de01ec0d88a210022155c26884c308fa13ac06c811f0a960c3c04b80e50062037c0b782370be60674060822100ea097a06fc0110aae047c00781510da63e1406f81b481cb003c00684d108fa13ac20e85a50ae21b4c32882c6812f01ec0d88a210022155c23e80d9023e02e455584110702170c2ca85b30652066410e8229053a039404b836d144503962b38a2280f7288420a807a81533b5406a8dbc80f7288405484c30022155c268847d09d6036436980df09a2130c23e84eb0da61a14352830f0b6205747b880d9023e3dcc0a8841123be0d24286863b0d62193c35792090956101c0c3822503ca45740ed91d50a720ae42b0830f1ee61434261815d01d201ec5468acf159a2b4456b822f092501ee2e38f730cee1f143bb87d30b5201ec59881b3026d037e08f8122815300442ab8a2101b2047c18784c302ba3dc423e81510d0602e41a691df06921094054811121ae45741af40a98022155c23e80d9023e130c1878f7315563dc409e834909560e048ef841108720d2c712822500c615aa017c09f1f710046054918b005e004418591711fbe0b142a080c7003a0c9491786d101f649a4841844102a20f840a390770b8100be01780a92316095c08a9171018e2d0459c8a6f1612188c23d87a0805f037c054918b061600442208151036200bc07f83c1046e0cb485386590daa3ba406680d51ca6374c2098c8281bf3f7c054c0f7081a004407b80df015210dc02d80e513ae282450583a11401039600880f701be0c1419291af07ba3eac11a8143027e06c42088fe103f215d42b540df80b627f2068c09d032501ee2d491cd22622d0a02dc05b002203dc05491af01d210dc03d80d105fa18940728a0f048e0aec134820081a303443f587e50e82080450b40d1964e06fc5cb40a987ba1b34370818515be3ecc8c9407ba35e03cc07c80e9086e468c1ee8ae10a0a0b0c03d867d05fa18940728a470fd60c843f187390fa6404c07e85491ab6091413582d90382277a03dca59148a1fac3f286ef0fc61ddc19086410c5211cc8f583b30cea0fa425c838b146605ac51e405b81ee016c03d80a9002205bc06887eb01be1f9425d874104022c1a068cb0d037e2d1a054c01101ee016c0b7807b0b42110432c801102de11040688b0b01522d52068c4c306262aac7e98fb902fa1b245fd80f3212647cc72981310c06058c0668e72818305441878f71013e034203dc07b0182037c25d8a1c8183016c07b801102de289a03dc01101ee016c1948a25098605441898aab02fa1b240db80170dba03d48f9405b820e016c2d084410cb203dc060807a81d70aec8dc40c181d60aec0df80c1168d03ae7e980f301d22c345838a150fd60c8431484730fc61f940d1837907d21ddc37784b916060dc41d98675160a12041ac856103a60f2a054c2bb0181016e07b810700b61a2c2e380a916862d4c25d80de8153289c1bc80df053a12ec25e84171669016e083811301522d445a18fb90c5211cc02d40a9943a044c08380f70c5211cc0b68fb900b703dc7e980f324620c4c0088329098611041218171014a02a46ad811d02ea0bb402d80ea8153133405441758652356c08e82ed04a64424075417181ee3f4c07983130d06004419484c3088205440db8c030a36024c214852a82db1b4c5aa85b11e9a0de442e416b814212042bd4113820e03dc261801101b20c3c0ae8a1d01d23dcc314847302262d548f48b3c8227066419481b1022602fc10e4113899a11040a88329061e06c428d8e89216e195408e80a9857202a451341079446044c31280f70172130c00885b1020e276411882eb0fae1bbc50e8243030603942398e9b04c23b5433d84810ace286a089c0f701722892083c44102a20c3c06c854b0466003c2e640f7940a03dc52081bf142500ce15e86d100663f4a07bc011144203dc3458305003208e428285eb058642242d88113098e44d4074810682271a2c60485ad1e063a84130810781ca290207bca5314423f4c07982c3060a467c008844102a203dc2a48d5b023a094c88480bf055103de51082c315363f4c0748a55064229041658a388153190419091b8810f02742c481ce808b21b40dc40118022021c8c5804501ee46bc21b8a8f01d22a5419080a90f262a4a054c087231602a407bc011010e462c5468045810e004402280f7235e03a421b918b0226041c18f89b50f261fa4561870f01762512089d1af01d2468c04c8437060a462c00c919f04521b3c089831f136a1e4c3f38aef0e6602ec168817904b62b92089caf315fe11cc31184bb07be044c3bc8a690fae3dcc346858515d103de0088087008a03dc8c5816b1592070c578416b810e01140b58415010e0614370918b0b0505ae043918b008a1b347b9842b0379041e57981c3159503de8d18099086e0c148c58ae10032467c5808af10452) (ReplayFast.packedGroup 6 0x392409383fd08d902ce11c82350452008408b8137047208d401082e102a223fc27480b2826f12a425786e2823708e411a8211045200840a982ef064a07dc08d8123055a0abc0358129022f116c0a884a911fe104428f811682470cec0dc84a9094213ac1fe8c3102a224046988cbd1aa6159c649411b8042041c1648021047208440a98127121e10442ba829d0ace33bc656821b18ed041e0a888fe81b708e409d402181b60ff405f811b00420b840918575053a04dc162815302aa007c021804b045208d420682f1020d04de40381451179048e36791fc823700841708325003a0d047d5833d0452036c3668117853a041e0a8897512ee258c2b382ff17b610344b640db82a225ca010c2e1064a008419e802100b216040a9815505e60b840a880b701b6007c037810703da41844be410785860b1415c815302aa057c1708325041211fc2408343020e15e206dc0590b02000c025840b13d500860a981f70422085411a823901de054c0aa815f02a2008420880db022e033c016840b09f626ea08bc387022e2fdc6098545201d036e0a880da822f054406d8ba6822b07f47a9845881270c1426486cb01263f3c16483230c0612ca049c30509921b2c7e7858f0d3e14b4929815100223ee40498556822700e401b9268822309dc0c140e79ee623fa051c24b002203ec1859083243a3e547ef855701ce309424d84990242028c2368069028d041e5028297142503fe78f8f35182e371207ec39508061e1c23c40f7933e03dc20a8a1481ef03dc4d087d7133e266c20284bb0d1a1614206899881ef265407b8a15133e134c04689a3030a187c28f8411132e03f41bc899c81fb267c23e88f881ef10544cf40f189020532076c08f225103ae056913281cb130c7ca807481bf103480240d98d0e1a2402940d192c602744b640c185b603b205ec069070902d659182bb15f501ee03d80d880eb288420a8a21081a01d451080110aae11f405a801b0aea171c2d885ad053a03042b38f511e8611dc05e40c196762d0c5a88a710a76034205cc0b9018103666cf80c91c3101d6510840d00e9030630b87171dfe19ac7ac40bd94da162459a40b98c3e1e5c38b8f450ce23c0204bc7bb0d6901d600d8a2100ea3ee484992310822021203ac0110aae054451084d109861a0c00d8fb924620f9425a842508fa141c1898075069618dc1af83ed06c610442b64075816a28847dc84c30626006c0088557017a0d7c1f68c030122134423e850706c60a2c2c0809702a21a0c91883e5096a109427f8099017201d432b80d901820a741148231229e0a8a060c0c1053a3c242b387b90f763de43b680df01ca478c58340e58c52321c56740df9b8a032472340c195b62d1c59f8b330c520d6c2b38f1e80eb090c14d91a900ea287431489fc817b28847e98097026a0c4c7dc84c30022155c0a884d10d06006c91883e5096a109427f847d0a0e02e42758697216e3d4c05a80bd0cae097c1fe83fb018208a4151829d01aa033423b8d851b0e175c5a140c1a286030406cca1516a62cbc06c8b42817b3f4c0088557246203cc268847d0a0e0c4c3418243017a090c91881172352030451140d988ee190c6df8f4507323c62060c29d0ace114205ec4c302a217442068351033502d62088a20812f28841898fb9098600442ab815109a21a0c00d923107ca12d421284ff08fa053404b845d0ad501d603a829c81270d1c145809301e1025e7dc92311fa603cc2b8809308fe13243418151029a0fe41a783ca80eb3b646cf839b1da900be04881b4803701d429180110aae0c3c00d81b1064a02f420384a5013e164430c807500362b7c7d580bd061e0c942918f730022155c23e847f0286025c7e985430da1006e0088557003611f406c811f00ea130c7b984d109d61b3c2918411069210841c08369235e03a428f802f00a301445228625140501463118629141100be2ba85b1053a01442b38a57148600bc50340519e6a3c7c1c48f42805f11dc028401b80ea148c00d80df01d600bc060803504760064233818901ca00442ab8085016a03cc08d814881cb00bc03a80110aae03040758f73006a08ec00c801b08ce037c844852306d2039489b811f07020d2424d9135027e15aa072c23b0c76039414e84771481030601780c100e900be07580df003601d42918f730022155c017846706de03dc2098034816b0c3c05a80a303d503de2158fd31f720d84079809f0146057c2f2402f8a460c3c00c82c3233e08ec2c68571005e1b42075c0df003601d42918f730022155c342864d064e18343288097211203ac09d830f02a216342b8800d0afd03ae00885570ca201d4193864d0d0a148c7b9830f02a2220c15c80eb0afe005600a817e81d7047c03e814901d228e45098a0514a612f439d40df803618ec03a8f730022155c237847f012e037c11d842b0032422407282b914aa461426791b881cb0064441831514aa284c50284cf01d5037e008855708fe2d5a04bc60d083d01ee06a80cd1b11006e03a85230022155c187801b012e03cc03d80a3016a1f0c24d85c5026a3f645ab823b07c60efa03dc01b002247742ab401b81ca01d403d80df0b6200442ab847f16ae08ec00c8523061e068407b814302b2027c2d182e500360d0a07bc0e500ea00442ab847f00f6037c2d88b57047600640d0801b0115)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c50a41a7828a044c0d081ad09de15d4162813f0b6206cc27785f5235e03ac166857503ea06bc0c18e43034e03146fd81171be106ce2048319026d06be2d88575056a04da0d6c415022506ae2e2888c834306844b441a99e3e3d0c0b38f34834f37d40628e32834b3af476381671da1068e75d82491d7106860728112833b0dec21d411380b602be1618a2080b728844b982c5140a027c5098139028a04fc0a8830524d2044c7e9805b226a294c2ab849f096e131c2e290cb247e02bc1c18a5501220ac20cdc3870ad106661c38478832f0e1c1ae4193870e407a0c8c38706ed06361c3837483170e1c1b94189873e0a720c3c3970539060e23a829c82ff0e4414e411787160a7207ac11701e9020e15f808282b32f2c0ac417d878e012202dc25700b505ee22f855281b3054413740cb89ae032a059c0d9040d029614e80b31ffe02920bcc579143e2d74166417788d611142218e72822f045c74084491e8905d6736846b088e3b320b4c1b106060c9417c40f59cfa3cac2238f3681af0f2c20b8168814716b409d8262806b10340d2400181ea2884162817502ee220c304816f01ea028c5108175058a05dc441808701ae48740fb8c4d01f62f0c24c90930b5a41ac01a80bb034e000470640d781ae2c82000ce2302de004416680a301f62f0c24e82910002192c827909e82ef03d4185921d01f628841628fec82eb0b1418590d281eb26ac0b782c5130626ec07a8989139d038e07080e302e30524009416f82de24320b2c22f0176058648c895b0356133c7a541598f8601d207ac0870eba2632040c2b902f603d404089e3023b027c48640f5860225cc4868fdf22e203ec04f8a5314720a044f1898905ca03d2040ca0501020aec5094081940a096417d808114a21b143658a55121a294c08e832112e600640438a41035640848e64081940a08c40408a550d822434529897302ca021c00c4081940a0bec2678081010e25cc19182b91105051e2068012826f051c7ad81371ed9051e0a386610cda3d3a0a3cf5d0cc63d1a09bc6671e99046e09389b681eb021c441408384960c8c041409f92e6148c08d8303003600447ef80fb243a3e540ea82c50aae027c24e8f490b22007c292814701ea018c612824f209e089208dc1b9047625cc272801a813b0564503409388fa0522004ca5114a600240099253127100265298a51023600240b08a5114a6046c004816f003626aa004c00902de04dc4b986cb0126022a004c16f045228144f181dd142628e417d809d026e1b2c04381ab062e25cc00884c923e6155c00485810b3229520b7cfdf12e5046e5298a5124a6046c5288a5324a626aa0b6d149010d028e16080a282d718a44e2415d89ea1e6a0acc6250c522e4a0a9ca6715f2161c503413d897e0f3c295413b827604f44f38a3c827b161c2c289dc827728ec4f2858b14ad04de03a89aa8253266c32189c6802f1a7c7e780170b71049e04e8962824708ac4f1411d8cfe19f45d0411b9fbe01d207ec42f01f9045e22184451d0d043e2ac810b8c8a0ef2077cbb30de5036e26a83ee818f134423e851e816702cc6cb8d98816717a41cb83911d7102968d680a51d8a0e6c76340a587220e4c7684097940e2be42588aec810f24344fa823513c608e4528808714a6036c114809712e6295417f8587109600445208a490c463edc3e887d90de23c24517847f0b1a159451c809d1f4a40345ed8ffd07520b5c0d685b30ac616ec24a85090f6218ec3078516812f08e43528034810f27d411c81b901b608d419286c114aa24340438a1312e63f4c7ef8033002203e47dc80f3140a02845208a49099e0aec2b88629032e2c4a043c973047206e43608a550452036c11a89e3064a0ce434180b3010e025c502832105f619fc52881511fa6004407c8fb901d2290452480ef0c520484052863b041617f415687e30fce091413387390de20b6413585b30382177a052c0110aae048408e82b3014a007c10983d08167054c15b820b0231025e1ff915a810f08e409d8239037208d404383390bd625ca043c08702f608e411a82290166026437f84f10a6a025c4ba8983139e161c17f81cf0e5a1f6460589c2812f05ec19280971506246407d80c722e20a1483590272126428411385b30bbe1ee47bc86ab0b9e2a1a04bc099064a042c5ce895901f6031c8b8828520d6409c84981cf21421ca404b410b85fe3e3c085917112ae161c0e7872d0fb21a4c25d894c82170bfc8358b73039e12ec90540b38472021c08782350166042c90e8fc50025042e8bd817b045225d44c189cf0b0e3e3c13189bb07e20bdc4e184bb06a605da059c301064a08340598271022d021e0878235047206e4360827f12ea09fc0bd822902160f4c05889830b1202740438deb0e4e1ca47bc87bb0bc6274433485fc821709fc4dd810b098a1bfc660410f8602043c28e811782b225ca083c21f138102fe0c580bf0b1214da05fc65d1709029e4bf8587137d012e4c2865f137900860598153004215dc053921e804302cc02c85810042054405f804b13d6103447f40bf81660544925897c816700840fb82110472048c05f80210422046c19282150166045c0a982e105de055400f8129213637b408386112119045e2548e490d76054c093891302a2259c5ff89708167046c108802102a612a425783250166) (ReplayFast.packedGroup 6 0x1ae007800d02be35cc20b80ac809b011c03a806300d605341628d0e808f033406a808f045201d40a88305235e468c0d684c323160044079801b0d9e1b3402884d1008e16c4192833d027204d45f080a91b1206d45fd8ff30432152420b83eb1b22373c02680491b5630a46e2412f824637ec096cdf702ce37ca091c1231be2045c6fa41238492219c6f740f99c6e391c08b8e3081df459405c408f9442048c5108229064a023c7eb8972811f08a4510812d011e03bc1928fa901a6033406a85d300121a2c04f807512e6220c07c90890b62016c0548d891af2415430284191ebe37144338daa81df03bc510412d9442027c80e408f8452288406b89730ba600241148a21013e0c148a5913521de000425b8a13011e281203ac07501f7120423f801112e501d602e8075013e407402e807501f625cc06980cd01aa08a42e980090d1604b4091c09f024627d2096c305064a0d1400e8fa9028a42242d88d791b1218147af8dc51b560ff408b8db481f7017403a80ef8452035e00c8972811f432c52a407588fa01d4008c0110aad01d602e822900ea0514274808a80eb105403a4079a4ca0c0c17381f080eb03542ba806109d2371a030d10512e9010e02183eb2089017e188869721590176510804f81ca25a2023c5b513ee08ac4f240298c8a19045924025944608c44ec402381ca288200ac0ef1d2601746c78015052a05fc0c38e951d223a3c2a881b7025d005600a805d1b1e013c02a8e0b07fa3a4200ac02501de3a4c0118e9d0cc63a6c74f80151d2a18140ad4025802a3a54014805d1b1e00940a340239d3e008c00a8e9507723a4402e8d8f1d1e18140e04023802a0eb474a401581de3a4c3368e9b0cce3a743398e8d00be3a7c023805d1b1e01841d18e8f01fa3d8c72a86f504f63f3414f8e97004616c46ed8699007e05e4064837d002a382a030c05f00ba363c0c983a31d1d017e0778e930cce3a743368e9b0ac201746c78e91079600940df81ba802b023c00a801e80bb03bc749805d078e3a548aa805d027206fc09c801307a601741e38e95075e3a4429f80750ea6406c03c80d70322017c0308e6b05423a2a06bc0ef1d26110c22281c31d3901e602e83af1d2203bc7498079088211140968e6a80f301741e38e95075e3a4429f83bb1d1e03bc7498191009a436c8088e5480eb01741e38e9507763a3c28a80ef1d26065c201842d1caa3a6c13d848480bb03bc749805d1d22092403a405d80ba01d674a817d1d3d01760778e9310ce3a3c83f9152808f01740778e93030601d41e3804680eb03bc7498183028e01e403a8e6b088a00a203ac075078e363a03cc0ef1d26060c74e84430051011e0778e9308e6253402e8d8f01de3a4c023818280bb03bc749818308e63a543338e9d121203bc74980791cd61114748855b1d2a11043368e9f0ce63a6c89f8e8d1fc6442c74c828d05823a2c29e829f00ba3a5c0ca85110baa3e343d1819a80f33a540778e9300f2156c74880251b1e04e48aa407988823a540778e930cda19cc74d8ff11d1901d60128e91008e43c2012c0ef1d2600940bf4047804a00a61d68e90804b00a4747805506e201dc07783b91d2a011c29f807501ae395401281bd00f101d60148e8f07723a5407791531d25011e02a8e950a7e063474a80ef1d26011c2228e6b038e1d9437c80751d1a04d472a8bab1d1615747fd40759d2a03bc3398e92808f01540148e8f038e06ec74d80ef1d26072c2188e55008e033c0648ddb1c160fac8e19045013e03ec03a41cb81de3a4c0cc87852036062a0ddc5330c2206ec7e841c780523a3c0778e931d3a199c1dc8e9480530dc40778e9300523a7422190970ec219ac74f87891d1a15e40cc8469085e04d472a4029805210740e0c0ef06e201dc1ac83cb0a9e3a4c3e7856f1d3610b44d987570f12071a014c02900aa07043ad86f900f1071e0cc8671088211147468bef03870a9473541c181de0dc403b835907963a4c4d98e9b036e056a0ddc16f0c6d056e293856f09fa42dc0b7863081df06ec74a815b078a0eac1db8d8f1d223a3c02a80ef1ec5064e01485151ec6004c37a83d3032506fe20b801282b706fc0e18e8f03820fac1f381c703763a540e58e91024a363c0a2814120523a3472a815b1d360a1c1328990839707040e18e8f07d6376c0e580cf1b1d072e0e187cd1d1d070e0e381bb1d2a40c408b8d8f1d2205140e541c1838e070c6c7814503763a540e08e8f022e3a440e5d11320d107060e381c31b1e051474681bb03823a520e1c1bb1d2a04948188e911d1e454474d84f908ae070a0e3c1bf0915070e3308e9c838340a43378e9a837706ec6c783c9036e15d20ddc1bb1d220f0c60b8e8f231e033c6ed41bf89d23a7a0c9cfcd032506f636f86f283770ec40dbc6051d3d06ce20781af835e10544b941af835e0c140d9823b0452174c20a80130002278c5208a050a5e002452986cb233d06b626181ac8367105451c41af882a021a0d6c011111a155a0d3c2ff12c50686181919e827f0ebc234413982261044085c1ad028a04e408981a10216069c06382c5027e46bc16182b900a225e488284cf1626259a0d6c113034206b409f91af12e9069e24880db07f6126c3a2410b822610340d081ad0aea044c09c82c3028a13bc16681a70d8e0c640c181af02163d120d7c183220a)) (q (ReplayFast.packedGroup 6 0x6e436c80090da1009e0338147003f019c8d791a3007e00241828151032606b48c5801101e60f9420885b109a20cec19a847d02d201347af84070122164400f814d23aa01a41ec80f8802b00bc00a80111219005600a802f004e11fc4864027805e05dc0048305121a023c04f80ad140a294c520809500a216c450984bb2196295487780c0800345c404f8000802b00bc00480271ee60054205895912320f3c7e284c709ae0fb41f5840f14a200c42c385cb071e034a013c013088200bc0048305011e027c007841f20d616b41bd809500ee3b4c76480c90fe601540c58e150ec22fec8e1878902ae3afc0cc842f1cad00567e280a1060a09cc8a58f73098e00bc03b800922e2023c07985910a92053408890890b62025400a8e7100f602a4013806d00de3a945af8eca805f01dc8d78147035a13a40198035066604d400884c3035a138427491af01e6462c0c991a3060a05442068411180600c40174035828e01dc00884c3035a13a4019800309c2468c8d7803f03260f948c5830502a205342c880830122104401881691fd2101c19a80a48067004416190be8013006c00481b3008200d40dc4009a4623ee47e984c9060a006c34f86830d16054404580ab06863ab41918009035a00ca004c1b90ba60022020c01b09920c1434f868302a201148d191af086e064c9188b610116495475683230067134c2758411233a05ac3e4848721ae0384236401b808200cc366816f00360362019c04100661324341830524622fec03c82e30021010604386cd0d96294405d869700be08bc0b780af0082005401980b70d821324341830502a202d47e98fb917f6035c00880190196415c1e7861321ae045431b80630b4a0ccc2938081031902be36680af006502ee3668033060a132435180af006613241828fb907da2fea043c6cd012a00cc366808703ee02be7e9816f003614c2019c6cd02de039405786cd0d9600cc02f8a510d82059205ac22f02c102be36686cb14a200cc02f822f03ee0c6c0b786c109921a0c1828151013e05647b790b71fa602ec2e880af022a0cd41998e171c1e16dc05a40af8d9a027c36086cb015d00ce366816f0d821b2c26480790022027c0ac83ed01ce0c141b18c0300660f44192906281cf027c057c323015e05b2072c01b0026006c07340d789ae004403c40c194a215d48828ed881073f148a582730142037482c801f023e0042033c1b3010e07dc08e823c809f0134209804f00ce030406b86d3009a11fc090832301e21cfc09f807d00fe3344041822d21aa094411e801b0211035e16186d28183013423f819c80cf013423f812100ce194421d80af0619019e368804f809a10440dc404d815a11f42068121009e0b04247918b06fe3314914814d082a00e455480eb190615d41c0806703f6170c08183090482418c06091a90099013e056847d081a0484027814d0e7e497c55484c301ca064c1829240809f02b4161804e815b288406b80ad144103e60ca805102ce03e4124815e832b06540d486712355065673b81631c41059e78b8f2f022e3d0a0a0c295030e3c8a024c0491b81026677a82f51dd501d66db81ad00ea03240678ecf1c7237e40218f112062240c79c401d81323f144b9400f8826174c20a840f0526023c0cb8195013e00044b9801900121a2c2d89089001e27d405d8e19189a0ff48fa92691bc63b2c1b480cf1d82367c0b381411da9003e20a840f013e00042e9801900121a2c84485b1060a023c2098345003a1814007805b1db23b2c0928d9e832f103c20a81af1441065620a8a20801b00340424193a316006a0b6c16d04f106463638cd4831f06cc87b417782ee2434000809f144105de8b8890c82eb05dc0ba418d9d62364c0928eb482ff3fa4926417d8a16269a0bccd7b02c6362a0b5c455090d05a6273850e82bf058c73f415b82d6264a0a1c14302b609240928dba82b736cc14a8f2c8287370c7a0817f1e6504b66e68f3d182e3c9a087c0ed1b7636a44338dc281db03b478a82951e3903b681881871e8103560698db31b76059c6d440d381a63c540bf8f0e81a7061c60b8f2c819b043c6a740a781ba063a014c0290ae5012e02589630b12029a056c09f0129017e4fa805f010e0c6c8f9890d064a1b040b780190022220c7e990d70066050c09a80f30b26152202fc16f00be006c49c405f82de006c49291f3063606c40b7808700bd02560d9816c80f3051c486406b9be6059c6fd404d834a068c08b88671d8901266e388671b59003e1fe800e808f011c7158e33022e38ea023c0471c52219c71a404782ce0924716400fa1be0fec110400b82721f82001c003008e034c06680d5011e105420684110aea01846c180eb1ba9000e001804701a60354047822900ea327c2698415081a181c026857500c2002c0358dfb22820ff4096400b993e03b48228ea3001602c489e8bd50292001c19282c5060602540b48217080e0e0c2314003808e034c06a808f0006003c024804d15521054035c57500c235d2026c411011d012601f840d2089003e04780470006104406980cd01aa023c1148075155235cc19f800f222e15d402482c5083617ec03c80b0801f360c124886700c235fc6be86cf07f643143054003808e034c06680d5011e08a403a800f0006013408482c50e7a43dc04586cd00d615d471390171bd1) (ReplayFast.packedGroup 6 0x7e01682c5018e009c03780c7005a0b142d88027003e00fc6e280cf019238040218e46807f009c007806c803f021c01f8093005a031c0488105058600cc16291cb003e003c001807101120cec19880e501e248241fe809703ca00740308059018a391a04bc0b101450226048802d0586000c00e8020810f00b41618033058a00fc063800300de01c6022830502062fec00a802702f101be0ad8625060d00fe01682c30122041416280c7088204d423085b1000600fc19d813680db0074030403f8b6200fc0288e59015203f4760403f9db23b6c3318ed0805b021c016803f00de037a016c091029e053408f808700e2055400f801d245201b40164087812205340a780c7006616c400e900502260412037c0330122053c0a6811f00e2055400f801d00db48a4082805f1fd101ae09389be80cb00742ba40599af237fc14a8e0080930dc4091806a805700ac0248d35030e3422024c29520623412015cbd3179e219c5e34013802600ac024814300c63d540928f3c8093019400980d500c604b2015c01300560124037857502850126009802b02863ffc06a402b80c63732009c013022a0d64087802b013601246c683fd02c63612015c09b009240c41fe8e44802700cc009802b1a92344429482228057004c04d83f300da0f6c27c802b1ffe3d0402c894b1ea101b600780130aea3c72032c529009f00cc1b34013809e36a40098dc900660f6a02cc03321e240140b84013802619b46dd4013802601642278bd90136038202cc03309f1013e027829500b23d7c6fe83fd018638f202cc0330027004c04884f8809f158407680631e4d012602d809520e20fcc229850e806f03ec0a5403580c63d72018c037006200d201bc0311ea900d67b085d91dc500c601885d50bb63b92018cf570bae3b72016c04902823d1c8188f1a800300040168117024a36b2016cdc7182e3c8a012c13b00b1002e2ff8025001616b40418242801700942ba800b00c630d4082801300be16040188103006a020c19d85f7029a00340bf8d091a6a061c016403580c630d42ba8013020600da012c5750016018c61a80130042009408189690026018c2ba800b186a0084012830322be000a012c5ad01060092010c0351d7a3b440c38d9a801715d4031800b012e0224085835702f602e2005c0971e62018c044800b014a01942f3857500aa0d5c043804f07ee03e4652802100d9013e2ba85e700c6025c0438f310112042c1ab8055033e02fc04080830b5a17dc8d28fab017202640278656810f0224085805506e20fcc00280f905de0ba49168086817f022400580a50aea01b204bc0890216179c2ba806300aa052c01c8aa9190601a40cf80971fce15e4008800d01ea00dc04cc081010605742d340978946025c040808303c23eac2d64097804600da043c065000e021203ec641017d01de16a8fe680db269c4d6817d220a059c73284331e2500de4d389ad134a05f488285971e2500364b4810900c1001601b80050272024404b806523aa01a403e8fe7009a126c033806d001a0474023406d8ac2011c310886702c639e201bc00502720244036807f006e00e4026814b00ee021c72d8e5f022a219c7304087814a110404c8561010e11840908eed0cce3bc204cc09908c2045477a40998132045477740998882045405280871df23c041fd842f134e027c0944077812204e40368039029600dc052807f009a001403b809921be118408a80f7024325bc2cb803312d903de05280f70ce63aa40908f1881ef029479081891d561da414880f682430a444b3409980fe026408ac00f0ae9026601c8037014a01fc00280910132003c03040999e1a3cac731842f12dd021e7758ef31dea03f472e406d803a0212002c09105120d6409c80871de60264002806d0c0219b477b4005851204e401e80051906164470e81631ce9021e17a8289007a021c08a80051906164471a811d82c639f208ac07d2281021e33982f501220a2401e8f2b077641ec3378f2e801b15d4234854f012e021c12f4005800a0032004c5f90011044e23080b881df001c1b440758ab603ba000c075000104460c880008213063c00041038326000207cc1690001024e049800081e706b400040f183560002073c4ef0001036e06d800081cb05cc00040e1827a0002063c0c70001037e446800081b3037c00040d78a3e0002069c1810001032e4208000818346bc00040bb830a0002015c02b000102de92a8000816b2b8400040af8e7a0002056c6e1000102ae1788000814b431c00040a1a11a0002046c08d0001027e2488000812f1344000409589ba0002048c47d0001023e2698000810f1b0c00040838d9a0002040c6c7000101be20d800080db105c000406789d60002031c4e90001017e273800080b7138c000405589c20002022c4c3000101062608000807f12fc0004035806a3aec8188d98806b0a544338d9480671034000401f838a000200ec4110001006e1918f7722bd00262fb90b48003003c510800104ae06e4486808f12e6007c00a801b0012006484485b1064e367c02d8882800300040bb897280032644000868b15aa24ac04f815314ce023c00f8015012e1f64396801d15220c944418113211200be2d88d9e803b027c53382ff131213dc00e8ae6800306e44b9800115aa006c57c400182de2d3400089588013))) (q (q (ReplayFast.packedGroup 5 0x1e0198006802716c4037806101fd002e32c85b1005202747ac8dd1024a3cfa004c00301f60452003c00f000603ec00385ad0096004c0a2806301160f640068f54800f000c0318ade8007039c00e80030066001a001c9030005001e0078005059a00440038009001616b40938a3b030644140258f408017000c00a823503e9002600a800707fa001400880eb0bea04ba003c00b002a001400880eb001e006400482b500d20bdc30a80bd0bee000c00a8139000a003c0428aa90296001c1919115055e089c16e81f3047900662fa80148017005420083fb000a004400180eb07b217d4004c047018a04ba001c0330012001400a8139011615e40408011227a02c4181915f0cb2000c2448175076a3aca004c019000a005409c808b0022003c004807f007600e42ba800b03de052c0688005002a04e40458579004e04bc191915f05ba48b2004c005002a04e4045857901060044007800900160efc00d8183009637f200dc005002a04e404585790102020c008806b020e069c08d81d720fa04aa004c015000a04e40458081003e002400d86590006008200dc0150272022c041800f1eea16c46f387552156006a013c083001e16b404080050cb2000c6f2807d1bc1002600280150272022c2bc808101060044007802706060efc8af80090202196405c402780d6041c08d81a703ae04ac074810d006d007e00a80050272022c040801102ba007c001802101a20c0c38e84ac804337946ef866b1bb9007e00280150272022c040815d09e20c8c08c801b0af6412c92d4019802a00f40028139011602041dd836b02ba1aa401e83bb06d614cc05c4015802a007c01082c31eea00640a780a70299008601980150042052400e9004804300540198005003a03ba00ac01f002a0014082802700aa017c019801d07e600ac30a80210a1e053407190f100e6006c0984027803a007c0458021802a007c16180030041007e00e808f01ae001400a801f0c2a009c033833b029e053406e90f100e6493409884fd09e2072431980b8804f001404780d7002a0fec02f809f004e053403a924c804f005404780d7000a0b1418c85b1026d007e0028033002a041400f805f07b60d9c06c814f05862fbc09b401f80660054082808f000a036c033833b029e09348c6815d017100560078064800b003c0328015000a0dc40198091003e0114060830501e6040c5fd8133003a013403b85c2803f007400a801f027200141b88033012203ac02480c5008e07d47d580d0803f00cc1dd85f4802b031c01682c50586000c00f8027111e031c01682c50586000c00f8027005e003c00a806c804f00b416280c700a1) (ReplayFast.packedGroup 3 0xcdc11e800b0082023405681d9002e018400a400b858a000c0078001067603ec00880610b6201bc2ba8f5a8003003c00182c3000a016c04a80010632196c0508bef013e023406584fd07ea00cc01280b28003000c04a806300b6003c07d857502160b14069800b017602b405b8f53216e14b402b82e900a6184c1f980008017000c031800f01f615d408582c3058a004400380050032389400d8013001630d4018401b800603ec162810b00350066001800f01f60044162810b0aea0064009801b87fa16c4028807a8033000c07d804e802300140084007800a0044192800f000e020c56f922f006602aa00ac6590199)) (q (ReplayFast.packedGroup 2 0xcc2d6804b1ec9000e0018005001600040038003001e018c11e808a8017018c0d040058006004400280fb00020032002c00301f6003c2ba80050006196400881df006900260008011000603ec004800d000a004404680b503be19640418f5c80030044003800301f6001400782c5058615d4000833b0662) (ReplayFast.packedGroup 1 0x1800100f1000e002800311f500060008022800b000403c400380ba000600480010022003c0018081015e04442d8806f0606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27890 : (runProg 6 (evenMask 217) (s27890,get4 s27890 0) p27890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s27890 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4106 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z5343 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6064,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2881,Z7024,Z2881,Z2881⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4444 u106 106),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1354,(R Z5493 u106 106),Z1354,Z1354⟩,⟨Z2286,Z6284,Z2286,Z2286⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7377,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z506,(R (R Z4917 u12 12) u14 14),Z506,Z506⟩,⟨(R u93 Z1527 93),Z5652,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6535,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,Z7721,Z3417,Z3417⟩⟩,⟨⟨Z927,(R Z5096 u14 14),Z927,Z927⟩,⟨(R u103 Z1809 103),(R Z5809 u48 48),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2734,Z6741,Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4170 u14 14) u48 48),Z35,Z35⟩,⟨Z1197,(R (R (R (R Z5368 u20 20) u32 32) u48 48) u84 84),Z1197,Z1197⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u60 Z2949 60),Z7122,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z282,(R Z4532 u32 32),Z282,Z282⟩,⟨Z1394,(R (R Z5537 u32 32) u48 48),Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6404,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7558,Z3208,Z3208⟩⟩,⟨⟨Z548,(R (R Z4968 u12 12) u32 32),Z548,Z548⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5700 u48 48),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2531 49),Z6576,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,Z7757,Z3503,Z3503⟩⟩,⟨⟨(R Z983 u84 84),(R Z5136 u14 14),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1844 u40 40),(R Z5868 u48 48),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2777,(R Z6828 u64 64),Z2777,Z2777⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4273 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R (R Z5398 u20 20) u48 48) u84 84) u106 106),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨(R u60 Z3005 60),Z7156,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4595 u106 106),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1442,(R Z5587 u32 32),Z1442,Z1442⟩,⟨(R u109 Z2358 109),Z6450,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3294,Z7649,Z3294,Z3294⟩⟩,⟨⟨Z606,(R Z5020 u12 12),Z606,Z606⟩,⟨(R Z1655 u80 80),(R (R (R Z5733 u32 32) u48 48) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),Z6648,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,Z7818,Z3575,Z3575⟩⟩,⟨⟨Z1102,(R Z5164 u14 14),Z1102,Z1102⟩,⟨Z1860,Z5984,Z1860,Z1860⟩,⟨Z2820,(R Z6868 u64 64),Z2820,Z2820⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4316,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,Z5430,Z1321,Z1321⟩,⟨Z2235,(R Z6230 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3054 60),Z7242,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4687,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),Z5615,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2469 104),Z6486,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3319,Z7680,Z3319,Z3319⟩⟩,⟨⟨Z722,(R Z5056 u12 12),Z722,Z722⟩,⟨Z1735,(R Z5770 u106 106),Z1735,Z1735⟩,⟨Z2628,Z6684,Z2628,Z2628⟩,⟨Z3647,(R Z7845 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z1133,(R (R Z5321 u20 20) u84 84),Z1133,Z1133⟩,⟨(R Z1948 u40 40),Z6020,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6977,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1173,(R (R Z5350 u20 20) u84 84),Z1173,Z1173⟩,⟨(R u103 Z2029 103),Z6076,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2886 104),Z7066,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4468,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1358,Z5505,Z1358,Z1358⟩,⟨(R Z2293 u124 124),Z6360,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7390,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R (R Z4945 u12 12) u20 20) u84 84) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1531 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7732 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z933 u84 84),(R Z5105 u14 14),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1820,(R Z5839 u106 106),Z1820,Z1820⟩,⟨Z2750,Z6745,Z2750,Z2750⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4183 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,(R (R Z5373 u20 20) u84 84),Z1201,Z1201⟩,⟨(R Z2133 u106 106),Z6122,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2962 60),Z7128,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z293,(R Z4547 u32 32),Z293,Z293⟩,⟨Z1404,Z5549,Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z6416,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),Z7590,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4978 u12 12),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1590 93),(R (R Z5710 u32 32) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R Z7767 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z1042,(R (R Z5142 u14 14) u32 32),Z1042,Z1042⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨Z2782,Z6843,Z2782,Z2782⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4288 u20 20) u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1260 29),(R (R (R Z5403 u20 20) u48 48) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2209,Z6180,Z2209,Z2209⟩,⟨Z3018,Z7161,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4614,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5596,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2365 109),Z6458,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3304,Z7655,Z3304,Z3304⟩⟩,⟨⟨(R Z613 u80 80),(R Z5028 u12 12),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5739 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6656,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3591,Z7825,Z3591,Z3591⟩⟩,⟨⟨Z1114,(R Z5179 u14 14),Z1114,Z1114⟩,⟨Z1864,Z5992,Z1864,Z1864⟩,⟨(R u103 Z2827 103),Z6875,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4336,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z5442,Z1330,Z1330⟩,⟨Z2239,Z6248,Z2239,Z2239⟩,⟨(R u60 Z3061 60),(R Z7291 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z459,(R Z4706 u48 48),Z459,Z459⟩,⟨(R u93 Z1491 93),Z5624,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2478 104),Z6496,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3326,(R Z7687 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z742 15),(R (R (R (R Z5077 u14 14) u20 20) u32 32) u84 84),(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R Z1760 u106 106),Z5778,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2651 u20 20),(R Z6700 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3654,Z7849,Z3654,Z3654⟩⟩,⟨⟨Z1140,(R (R Z5326 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u104 Z1962 104),(R Z6028 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2869 104),Z6986,(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4139 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R (R Z5357 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6084,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2921 113),Z7108,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4494 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z5516 u48 48),Z1369,Z1369⟩,⟨(R u45 Z2299 45),Z6380,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),Z7503,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4950 u12 12) u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1535 93),Z5668,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,(R Z7740 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5122 u14 14) u48 48),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1827,(R (R Z5846 u48 48) u106 106),Z1827,Z1827⟩,⟨Z2764,Z6815,Z2764,Z2764⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4254 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1217 8),(R (R Z5378 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2152,Z6134,Z2152,Z2152⟩,⟨(R (R Z2993 u106 106) u124 124),Z7134,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4555,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1409,(R Z5554 u48 48),Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z6430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,Z7634,Z3244,Z3244⟩⟩,⟨⟨(R Z564 u79 79),(R Z4998 u12 12),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1637,(R Z5715 u32 32),Z1637,Z1637⟩,⟨(R u113 Z2555 113),(R Z6598 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3538,(R Z7781 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5151 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z5964,Z1852,Z1852⟩,⟨Z2786,Z6850,Z2786,Z2786⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4296 u20 20) u48 48) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5408 u20 20) u48 48) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2218,Z6192,Z2218,Z2218⟩,⟨Z3044,Z7170,Z3044,Z3044⟩⟩,⟨⟨(R u8 Z365 8),(R Z4651 u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1470 29),(R (R Z5601 u32 32) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z6470,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3311 u124 124),Z7667,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5040 u12 12) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5748 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,Z7834,Z3620,Z3620⟩⟩,⟨⟨Z1119,(R (R Z5186 u14 14) u48 48),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6004,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2835,Z6881,Z2835,Z2835⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4364,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z5460 u32 32),Z1341,Z1341⟩,⟨Z2244,Z6258,Z2244,Z2244⟩,⟨(R u60 Z3068 60),Z7340,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4718,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1495 93),(R Z5636 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6512,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z7695,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5082 u14 14) u20 20) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R Z5796 u106 106),Z1765,Z1765⟩,⟨(R Z2677 u84 84),(R Z6712 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3675⟩,⟨⟨Z1145,(R (R Z5330 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1975,Z6040,Z1975,Z1975⟩,⟨Z2873,Z6994,Z2873,Z2873⟩,(R (R (R Z4058 u12 12) u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4155 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,(R (R Z5362 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u104 Z2068 104),Z6092,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u113 Z2934 113),Z7115,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z247,(R (R Z4526 u32 32) u106 106),Z247,Z247⟩,⟨Z1386,(R Z5527 u48 48),Z1386,Z1386⟩,⟨(R u109 Z2313 109),Z6392,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3196,Z7508,Z3196,Z3196⟩⟩,⟨⟨Z541,(R (R Z4961 u12 12) u48 48),Z541,Z541⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5688 u48 48) u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,Z7752,Z3495,Z3495⟩⟩,⟨⟨Z979,(R Z5129 u14 14),Z979,Z979⟩,⟨Z1834,(R Z5856 u48 48),Z1834,Z1834⟩,⟨Z2773,Z6822,Z2773,Z2773⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4262 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,(R (R (R Z5385 u20 20) u48 48) u84 84),Z1236,Z1236⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7144 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4576,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1413,(R Z5571 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,Z7643,Z3261,Z3261⟩⟩,⟨⟨Z599,(R (R (R Z5007 u12 12) u32 32) u48 48),Z599,Z599⟩,⟨Z1647,(R (R Z5720 u32 32) u48 48),Z1647,Z1647⟩,⟨Z2574,Z6634,Z2574,Z2574⟩,⟨Z3564,(R Z7786 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5159 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1856 104),Z5976,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2810 u39 39),Z6863,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4308 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,(R (R Z5417 u20 20) u84 84),Z1309,Z1309⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R Z3048 u124 124),Z7235,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4667 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5606 u32 32),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2420 109),Z6478,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3315 u124 124),Z7675,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5049 u12 12) u48 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,Z7840,Z3639,Z3639⟩⟩,⟨⟨Z1125,(R (R (R Z5316 u20 20) u32 32) u84 84),Z1125,Z1125⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨Z2847,Z6911,Z2847,Z2847⟩,Z3877⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4402 u48 48),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1348,Z5480,Z1348,Z1348⟩,⟨(R (R Z2264 u12 12) u48 48),Z6272,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7353,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4909 u12 12) u14 14),Z496,Z496⟩,⟨(R u93 Z1499 93),(R Z5645 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z6524,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5087 u14 14) u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R Z5801 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),Z6728,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩,⟨⟨Z1154,(R (R Z5339 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6052,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2877,(R Z7008 u64 64),Z2877,Z2877⟩,(R (R Z4079 u12 12) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4113 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1169,(R (R (R Z5345 u20 20) u84 84) u106 106),Z1169,Z1169⟩,⟨(R u103 Z2015 103),Z6066,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u104 Z2882 104),Z7028,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z189 u72 72),Z4448,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1355,(R Z5499 u48 48),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u124 124),Z6286,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7381,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4940 u12 12) u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1528 93),(R Z5653 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3418,Z7724,Z3418,Z3418⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5097 u14 14) u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1810 103),(R Z5810 u48 48),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2746,Z6742,Z2746,Z2746⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4174 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,(R (R (R Z5369 u20 20) u32 32) u84 84),Z1198,Z1198⟩,⟨(R u45 Z2084 45),Z6106,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),Z7123,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z290,(R (R Z4534 u32 32) u48 48),Z290,Z290⟩,⟨Z1395,(R Z5538 u32 32),Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7559,Z3209,Z3209⟩⟩,⟨⟨Z554,(R (R Z4972 u12 12) u106 106),Z554,Z554⟩,⟨(R u93 Z1580 93),(R Z5701 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R Z7758 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z985 u84 84),(R Z5137 u14 14),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u104 Z1845 104),Z5871,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2778,Z6839,Z2778,Z2778⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4274 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5399 u20 20) u84 84) u106 106),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2197,Z6160,Z2197,Z2197⟩,⟨(R u60 Z3006 60),(R Z7157 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4599,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1445,(R Z5591 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2359 109),Z6452,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3298,(R Z7651 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z607,(R (R Z5022 u12 12) u106 106),Z607,Z607⟩,⟨(R Z1656 u80 80),(R (R Z5734 u32 32) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2587 49),(R Z6650 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3579,Z7820,Z3579,Z3579⟩⟩,⟨⟨Z1107,(R (R (R Z5173 u14 14) u48 48) u106 106),Z1107,Z1107⟩,⟨(R u104 Z1861 104),Z5986,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u103 Z2821 103),Z6869,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z5432 u32 32),Z1322,Z1322⟩,⟨Z2236,(R Z6232 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3055 60),Z7259,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4691,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5616,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2472 104),Z6488,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3320,(R Z7681 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z5073 u14 14) u20 20) u84 84),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1736,(R Z5772 u106 106),Z1736,Z1736⟩,⟨(R u60 Z2633 60),(R Z6688 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3649,Z7846,Z3649,Z3649⟩⟩,⟨⟨Z1134,(R (R (R Z5322 u20 20) u48 48) u84 84),Z1134,Z1134⟩,⟨(R Z1950 u40 40),Z6022,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6979,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4131 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z5351 u20 20) u84 84),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6078,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2888,Z7083,Z2888,Z2888⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4470 u32 32),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨(R (R Z2294 u106 106) u124 124),Z6362,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3158,Z7489,Z3158,Z3158⟩⟩,⟨⟨(R Z511 u106 106),(R (R (R Z4946 u12 12) u20 20) u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1532 93),(R Z5661 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),Z6547,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7734,Z3463,Z3463⟩⟩,⟨⟨Z934,(R Z5109 u14 14),Z934,Z934⟩,⟨Z1821,(R Z5841 u106 106),Z1821,Z1821⟩,⟨Z2754,Z6767,Z2754,Z2754⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1204 8),(R (R (R Z5375 u20 20) u84 84) u106 106),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2138,Z6130,Z2138,Z2138⟩,⟨Z2965,Z7130,Z2965,Z2965⟩⟩,⟨⟨(R Z294 u72 72),(R Z4550 u32 32),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1406,Z5550,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z7591,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4986 u12 12) u48 48),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1592 93),(R Z5711 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3530,Z7776,Z3530,Z3530⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5143 u14 14) u32 32) u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1849 104),Z5958,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2783,Z6845,Z2783,Z2783⟩,Z3813⟩⟩,⟨⟨⟨Z87,(R (R (R Z4293 u20 20) u48 48) u84 84),Z87,Z87⟩,⟨(R u93 Z1281 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z6184,Z2210,Z2210⟩,⟨Z3037,Z7164,Z3037,Z3037⟩⟩,⟨⟨(R u8 Z359 8),Z4615,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5597,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2394 45),Z6460,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3305,Z7657,Z3305,Z3305⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5036 u12 12) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5743 u32 32) u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3595,Z7830,Z3595,Z3595⟩⟩,⟨⟨Z1116,(R Z5182 u14 14),Z1116,Z1116⟩,⟨Z1868,Z5994,Z1868,Z1868⟩,⟨(R u103 Z2830 103),Z6876,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4342 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1332,(R Z5449 u48 48),Z1332,Z1332⟩,⟨Z2240,Z6252,Z2240,Z2240⟩,⟨(R u60 Z3062 60),Z7308,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4714,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),(R Z5632 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2484 u80 80),Z6500,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3327,Z7688,Z3327,Z3327⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R (R Z5078 u14 14) u20 20) u84 84),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1761,Z5784,Z1761,Z1761⟩,⟨Z2660,Z6704,Z2660,Z2660⟩,⟨Z3671,(R Z7851 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1142,(R (R Z5327 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u104 Z1963 104),Z6030,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2870,Z6987,Z2870,Z2870⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4147 u14 14) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R (R (R Z5358 u20 20) u48 48) u84 84),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6086,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2927 113),Z7111,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4498,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z5519,Z1370,Z1370⟩,⟨(R u45 Z2303 45),Z6382,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3182 u64 64),Z7505,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4951 u12 12) u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1536 93),Z5671,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z6554,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7748,Z3489,Z3489⟩⟩,⟨⟨(R Z959 u20 20),(R Z5125 u14 14),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,(R Z5848 u106 106),Z1828,Z1828⟩,⟨Z2768,Z6818,Z2768,Z2768⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4256 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R Z5380 u20 20) u84 84),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2156,Z6136,Z2156,Z2156⟩,⟨(R Z2994 u124 124),Z7138,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z298,Z4556,Z298,Z298⟩,⟨Z1410,Z5557,Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z6432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3245,Z7636,Z3245,Z3245⟩⟩,⟨⟨Z593,(R Z5000 u12 12),Z593,Z593⟩,⟨Z1639,(R Z5716 u32 32),Z1639,Z1639⟩,⟨(R u113 Z2556 113),(R Z6600 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,Z7782,Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5155 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨Z2787,Z6851,Z2787,Z2787⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4298 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5410 u20 20) u48 48) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨Z3045,(R Z7172 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4652 u106 106),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1473 29),(R Z5602 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6472,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3312 u124 124),Z7668,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5041 u12 12) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5749 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6670 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7835,Z3632,Z3632⟩⟩,⟨⟨Z1121,(R Z5188 u14 14),Z1121,Z1121⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4375,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z5462 u32 32),Z1343,Z1343⟩,⟨(R u60 Z2245 60),Z6260,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3072 60),Z7341,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z486,Z4719,Z486,Z486⟩,⟨(R u93 Z1496 93),(R Z5637 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z6514,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5083 u14 14) u20 20) u48 48) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),(R (R Z5797 u48 48) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6713,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3677⟩,⟨⟨Z1146,(R (R Z5334 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6046,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u104 Z2874 104),Z6995,(R u104 Z2874 104),(R u104 Z2874 104)⟩,(R (R (R Z4060 u12 12) u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4163 u14 14) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R (R (R Z5363 u20 20) u32 32) u84 84),Z1193,Z1193⟩,⟨(R u104 Z2070 104),Z6096,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2939 113),Z7116,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z257,(R (R Z4527 u32 32) u106 106),Z257,Z257⟩,⟨Z1388,Z5528,Z1388,Z1388⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7509,Z3205,Z3205⟩⟩,⟨⟨Z542,(R Z4962 u12 12),Z542,Z542⟩,⟨(R u29 Z1566 29),(R Z5691 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R Z6566 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R Z7753 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z980,(R (R Z5131 u14 14) u106 106),Z980,Z980⟩,⟨Z1838,Z5859,Z1838,Z1838⟩,⟨Z2774,Z6823,Z2774,Z2774⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4266 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,(R (R Z5386 u20 20) u84 84),Z1242,Z1242⟩,⟨Z2160,Z6148,Z2160,Z2160⟩,⟨Z2999,Z7152,Z2999,Z2999⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4583,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u60 Z1417 60),(R Z5579 u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,Z7645,Z3263,Z3263⟩⟩,⟨⟨Z600,(R (R Z5008 u12 12) u32 32),Z600,Z600⟩,⟨Z1650,(R Z5721 u32 32),Z1650,Z1650⟩,⟨Z2575,Z6636,Z2575,Z2575⟩,⟨Z3566,Z7789,Z3566,Z3566⟩⟩,⟨⟨Z1091,(R (R Z5160 u14 14) u48 48),Z1091,Z1091⟩,⟨(R u104 Z1857 104),Z5978,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2813 u39 39),Z6864,(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4310 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1311,Z5418,Z1311,Z1311⟩,⟨Z2225,Z6216,Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z7238,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4671 u106 106),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1484 93),(R Z5607 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6480,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3316 u124 124),Z7676,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5050 u12 12) u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1723,Z5757,Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z6678,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,(R Z7841 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z1127,(R (R Z5317 u20 20) u84 84),Z1127,Z1127⟩,⟨(R Z1945 u40 40),Z6014,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2853,Z6947,Z2853,Z2853⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4426 u32 32),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1349,(R (R Z5489 u48 48) u106 106),Z1349,Z1349⟩,⟨Z2273,Z6274,Z2273,Z2273⟩,⟨(R (R u60 Z3078 60) u64 64),Z7363,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z497,(R (R (R Z4910 u12 12) u14 14) u32 32),Z497,Z497⟩,⟨(R u29 Z1505 29),(R Z5646 u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,Z7715,Z3395,Z3395⟩⟩,⟨⟨Z883,(R Z5089 u14 14),Z883,Z883⟩,⟨(R u103 Z1796 103),Z5803,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),Z6736,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩,⟨⟨Z1155,(R (R Z5340 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6054,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u104 Z2878 104),Z7016,(R u104 Z2878 104),(R u104 Z2878 104)⟩,(R (R Z4080 u12 12) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4126 u14 14) u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R (R (R Z5347 u20 20) u48 48) u84 84),Z1171,Z1171⟩,⟨(R u103 Z2019 103),Z6068,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u104 Z2883 104),Z7029,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4450 u48 48),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1356,(R Z5501 u48 48),Z1356,Z1356⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6292 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7383,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z508 u106 106),(R (R (R Z4942 u12 12) u20 20) u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1529 93),(R Z5654 u32 32),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),Z6542,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩,⟨⟨(R Z931 u84 84),(R Z5098 u14 14),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨Z2748,Z6743,Z2748,Z2748⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4175 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1199,(R (R (R Z5371 u20 20) u32 32) u84 84),Z1199,Z1199⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z7125,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z291,(R Z4538 u32 32),Z291,Z291⟩,⟨Z1396,(R Z5541 u32 32),Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z6410,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7575,Z3211,Z3211⟩⟩,⟨⟨Z558,(R (R Z4974 u12 12) u48 48),Z558,Z558⟩,⟨(R u93 Z1581 93),Z5704,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,Z7761,Z3506,Z3506⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5139 u14 14) u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1846,Z5935,Z1846,Z1846⟩,⟨Z2780,Z6841,Z2780,Z2780⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4276 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R (R Z5401 u20 20) u84 84) u106 106),Z1254,Z1254⟩,⟨Z2198,(R Z6166 u64 64),Z2198,Z2198⟩,⟨(R u60 Z3009 60),Z7158,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4606,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1451,Z5592,Z1451,Z1451⟩,⟨(R u109 Z2363 109),Z6454,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3299,Z7653,Z3299,Z3299⟩⟩,⟨⟨Z611,(R (R Z5024 u12 12) u48 48),Z611,Z611⟩,⟨(R Z1657 u80 80),(R (R Z5736 u32 32) u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2588 49),(R Z6652 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,Z7821,Z3585,Z3585⟩⟩,⟨⟨Z1108,(R (R Z5176 u14 14) u106 106),Z1108,Z1108⟩,⟨(R u104 Z1862 104),Z5988,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2822,Z6871,Z2822,Z2822⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,(R Z5436 u106 106),Z1323,Z1323⟩,⟨Z2237,Z6244,Z2237,Z2237⟩,⟨(R u60 Z3056 60),Z7272,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4694 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),(R Z5618 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,(R Z6490 u64 64),Z2473,Z2473⟩,⟨Z3323,(R Z7684 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),(R (R (R Z5075 u14 14) u20 20) u84 84),(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨Z1737,(R Z5773 u106 106),Z1737,Z1737⟩,⟨(R u60 Z2639 60),Z6692,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3651,(R Z7847 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z1135,(R (R Z5323 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u104 Z1954 104),Z6024,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2867,Z6980,Z2867,Z2867⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4132 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R (R Z5353 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6080,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u49 Z2895 49),Z7102,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4474,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R Z5510 u32 32),Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z6368,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),Z7501,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,(R (R (R (R Z4947 u12 12) u20 20) u48 48) u84 84),Z512,Z512⟩,⟨(R u93 Z1533 93),(R Z5662 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7735,Z3464,Z3464⟩⟩,⟨⟨Z936,(R (R Z5110 u14 14) u48 48),Z936,Z936⟩,⟨Z1822,(R (R Z5843 u48 48) u106 106),Z1822,Z1822⟩,⟨Z2757,Z6774,Z2757,Z2757⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4186 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1205,(R (R Z5376 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2150,Z6131,Z2150,Z2150⟩,⟨Z2979,Z7131,Z2979,Z2979⟩⟩,⟨⟨(R Z295 u72 72),(R Z4551 u32 32),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1407,(R Z5552 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z6426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z7625,Z3237,Z3237⟩⟩,⟨⟨Z562,(R Z4987 u12 12),Z562,Z562⟩,⟨(R u93 Z1594 93),(R (R Z5712 u32 32) u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,Z7777,Z3531,Z3531⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5144 u14 14) u32 32),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 Z1850 104),Z5960,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2784,(R Z6847 u64 64),Z2784,Z2784⟩,Z3816⟩⟩,⟨⟨⟨Z88,(R (R (R Z4294 u20 20) u48 48) u84 84),Z88,Z88⟩,⟨(R u93 Z1286 93),(R (R Z5406 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨Z3041,Z7165,Z3041,Z3041⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4616,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u29 Z1468 29),(R Z5598 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6466,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3306,Z7658,Z3306,Z3306⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5037 u12 12) u48 48) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5745 u32 32) u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6664,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3596,(R Z7831 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z1117,(R (R Z5183 u14 14) u48 48),Z1117,Z1117⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u103 Z2832 103),(R Z6877 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,(R (R Z5457 u32 32) u106 106),Z1335,Z1335⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨(R u60 Z3066 60),Z7334,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4715,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1493 93),(R (R Z5633 u48 48) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6508,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,Z7690,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5079 u14 14) u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),Z5785,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2675 u124 124),(R Z6706 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3672,(R Z7852 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1143,(R (R Z5328 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u104 Z1966 104),Z6034,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2871,Z6989,Z2871,Z2871⟩,(R (R Z4051 u12 12) u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4148 u14 14) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,(R (R Z5359 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6088,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u113 Z2928 113),Z7113,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4515 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,Z5520,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z6384,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7506,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4955 u12 12) u32 32),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,(R Z5673 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z6556,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7749,Z3491,Z3491⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5127 u14 14) u32 32),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,(R Z5849 u106 106),Z1832,Z1832⟩,⟨Z2769,Z6819,Z2769,Z2769⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4258 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,(R (R Z5381 u20 20) u84 84),Z1229,Z1229⟩,⟨Z2157,Z6142,Z2157,Z2157⟩,⟨(R (R Z2995 u106 106) u124 124),Z7139,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4563 u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1411,(R (R Z5567 u48 48) u106 106),Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z6434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,Z7637,Z3258,Z3258⟩⟩,⟨⟨Z594,(R (R Z5003 u12 12) u32 32),Z594,Z594⟩,⟨Z1641,(R (R Z5718 u32 32) u106 106),Z1641,Z1641⟩,⟨(R u113 Z2557 113),Z6630,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,Z7784,Z3545,Z3545⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5156 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5968,Z1854,Z1854⟩,⟨Z2789,Z6853,Z2789,Z2789⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4300 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R (R (R Z5411 u20 20) u48 48) u84 84),Z1304,Z1304⟩,⟨Z2220,Z6208,Z2220,Z2220⟩,⟨(R Z3046 u124 124),Z7203,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4656 u48 48) u106 106),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u29 Z1474 29),(R (R Z5603 u32 32) u48 48),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),Z6474,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3313 u124 124),Z7670,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5042 u12 12) u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5752 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6672 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,(R Z7836 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1122,(R (R Z5313 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1930,Z6008,Z1930,Z1930⟩,⟨Z2841,Z6895,Z2841,Z2841⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4378 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1345,(R Z5474 u106 106),Z1345,Z1345⟩,⟨(R u60 Z2250 60),Z6268,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7344,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z488,Z4731,Z488,Z488⟩,⟨(R u93 Z1497 93),Z5642,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6516,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5084 u14 14) u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5798 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6725,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3707⟩,⟨⟨Z1147,(R (R (R Z5335 u20 20) u48 48) u84 84),Z1147,Z1147⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6048,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2875,Z7002,Z2875,Z2875⟩,(R (R Z4077 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4164 u14 14) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1195,(R (R (R (R Z5366 u20 20) u32 32) u84 84) u106 106),Z1195,Z1195⟩,⟨(R u104 Z2073 104),(R Z6098 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2942,Z7119,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4528 u32 32) u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1390,(R Z5533 u32 32),Z1390,Z1390⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7510,Z3206,Z3206⟩⟩,⟨⟨Z546,(R Z4964 u12 12),Z546,Z546⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5693 u48 48),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2529 49),(R Z6568 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,Z7754,Z3498,Z3498⟩⟩,⟨⟨Z981,(R Z5132 u14 14),Z981,Z981⟩,⟨(R Z1839 u40 40),(R Z5864 u48 48),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2775,Z6824,Z2775,Z2775⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4270 u20 20) u32 32) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5388 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2161,Z6150,Z2161,Z2161⟩,⟨(R u60 Z3000 60),Z7153,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4584,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5580 u48 48),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2337 45),(R Z6446 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3292,Z7646,Z3292,Z3292⟩⟩,⟨⟨Z601,(R (R Z5010 u12 12) u32 32),Z601,Z601⟩,⟨(R Z1653 u80 80),(R Z5723 u32 32),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),Z6640,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,(R Z7790 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1095,(R Z5161 u14 14),Z1095,Z1095⟩,⟨Z1858,Z5980,Z1858,Z1858⟩,⟨(R u103 Z2816 103),Z6866,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4314,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,(R Z5420 u32 32),Z1315,Z1315⟩,⟨Z2230,Z6220,Z2230,Z2230⟩,⟨(R Z3050 u124 124),Z7239,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4672 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),(R Z5610 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2466 104),Z6482,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3317,(R Z7677 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u80 80),(R Z5052 u12 12),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1733,Z5759,Z1733,Z1733⟩,⟨(R u113 Z2616 113),Z6680,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3642,(R Z7842 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1131,(R (R Z5318 u20 20) u84 84),Z1131,Z1131⟩,⟨(R Z1946 u40 40),Z6016,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2863 u40 40),Z6971,(R Z2863 u40 40),(R Z2863 u40 40)⟩,Z3879⟩⟩,⟨⟨⟨Z176,(R Z4427 u32 32),Z176,Z176⟩,⟨Z1350,(R Z5490 u106 106),Z1350,Z1350⟩,⟨Z2275,Z6276,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7364,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z499,(R (R Z4912 u12 12) u14 14),Z499,Z499⟩,⟨(R u29 Z1507 29),Z5648,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R Z6532 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3410,Z7716,Z3410,Z3410⟩⟩,⟨⟨(R Z906 u20 20),(R Z5092 u14 14),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,Z5806,Z1800,Z1800⟩,⟨(R u113 Z2713 113),Z6738,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩,⟨⟨Z1158,(R (R (R Z5341 u20 20) u32 32) u84 84),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6056,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2879,Z7017,Z2879,Z2879⟩,(R Z4087 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4128 u14 14) u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R (R Z5348 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u103 Z2022 103),Z6074,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u104 Z2885 104),Z7034,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z191 u84 84),Z4454,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1357,(R Z5502 u48 48),Z1357,Z1357⟩,⟨(R (R Z2292 u106 106) u124 124),Z6354,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7386,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R Z4943 u12 12) u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1530 93),(R (R Z5656 u32 32) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),Z6544,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7730,Z3460,Z3460⟩⟩,⟨⟨(R Z932 u84 84),(R Z5101 u14 14),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2749,Z6744,Z2749,Z2749⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4182 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,(R (R (R Z5372 u20 20) u32 32) u84 84),Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z6120,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2960 60),Z7126,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z292,(R Z4539 u32 32),Z292,Z292⟩,⟨Z1401,Z5545,Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6412,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3233 u64 64),Z7576,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4977 u12 12),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1583 93),Z5707,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),Z6582,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,(R Z7762 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z988,(R (R (R Z5141 u14 14) u32 32) u106 106),Z988,Z988⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,⟨Z2781,Z6842,Z2781,Z2781⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4280 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5402 u20 20) u84 84) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R Z6168 u64 64),Z2199,Z2199⟩,⟨Z3011,Z7160,Z3011,Z3011⟩⟩,⟨⟨(R u8 Z356 8),Z4608,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5593 u48 48),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z6456,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3300,Z7654,Z3300,Z3300⟩⟩,⟨⟨(R Z612 u80 80),(R Z5027 u12 12),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1658 u80 80),(R (R Z5737 u32 32) u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2589 49),Z6654,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3589,(R Z7822 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z1111,(R (R Z5177 u14 14) u106 106),Z1111,Z1111⟩,⟨(R u104 Z1863 104),Z5990,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u103 Z2823 103),(R Z6873 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4334,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R Z5438 u48 48),Z1327,Z1327⟩,⟨Z2238,Z6246,Z2238,Z2238⟩,⟨(R u60 Z3060 60),Z7285,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z455,(R Z4696 u48 48),Z455,Z455⟩,⟨(R u93 Z1490 93),(R Z5620 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2475 104),(R Z6492 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3325,Z7685,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5076 u14 14) u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1759 u106 106),Z5775,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u60 Z2645 60),Z6696,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3653,(R Z7848 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z1137,(R (R Z5325 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u104 Z1961 104),(R Z6026 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2868,Z6985,Z2868,Z2868⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4134 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R (R (R Z5356 u20 20) u84 84) u106 106),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6082,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2916,Z7107,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z221 65),Z4476,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R Z5514 u106 106),Z1368,Z1368⟩,⟨(R u45 Z2298 45),Z6376,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u64 64),Z7502,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4948 u12 12) u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1534 93),Z5666,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z6550,Z2522,Z2522⟩,⟨Z3465,Z7736,Z3465,Z3465⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5120 u14 14) u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1826,(R (R Z5845 u48 48) u106 106),Z1826,Z1826⟩,⟨Z2762,Z6794,Z2762,Z2762⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4187 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1211 8),(R (R (R Z5377 u20 20) u48 48) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨Z2990,Z7132,Z2990,Z2990⟩⟩,⟨⟨(R Z296 u72 72),(R Z4552 u32 32),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1408,Z5553,Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z6428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7630,Z3242,Z3242⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4991 u12 12) u32 32),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R Z1604 u79 79),(R Z5713 u32 32),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,Z7779,Z3536,Z3536⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5150 u14 14) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 Z1851 104),Z5962,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2785,Z6849,Z2785,Z2785⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4295 u20 20) u48 48) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,Z6188,Z2217,Z2217⟩,⟨Z3042,Z7167,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4619,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1469 29),(R Z5599 u32 32),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6468,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3310,(R Z7659 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5038 u12 12) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5746 u32 32) u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6666,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7832 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z1118,(R (R Z5185 u14 14) u48 48),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6002,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2833 103),Z6878,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4363,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,(R (R Z5459 u32 32) u48 48),Z1336,Z1336⟩,⟨Z2242,Z6256,Z2242,Z2242⟩,⟨(R u60 Z3067 60),Z7336,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4716,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),(R Z5634 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7691,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5081 u14 14) u20 20) u84 84) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),Z5788,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6708 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3674⟩,⟨⟨Z1144,(R (R (R Z5329 u20 20) u32 32) u84 84),Z1144,Z1144⟩,⟨Z1969,Z6038,Z1969,Z1969⟩,⟨(R u104 Z2872 104),Z6992,(R u104 Z2872 104),(R u104 Z2872 104)⟩,(R (R Z4052 u12 12) u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4151 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R (R Z5361 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u104 Z2067 104),Z6090,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2933 113),Z7114,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z244,(R Z4519 u32 32),Z244,Z244⟩,⟨Z1383,Z5526,Z1383,Z1383⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6386,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3195,Z7507,Z3195,Z3195⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4959 u12 12) u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1564 29),(R Z5675 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6560,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,Z7751,Z3493,Z3493⟩⟩,⟨⟨Z962,(R Z5128 u14 14),Z962,Z962⟩,⟨Z1833,(R Z5852 u106 106),Z1833,Z1833⟩,⟨Z2771,Z6820,Z2771,Z2771⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1231,(R (R (R Z5383 u20 20) u84 84) u106 106),Z1231,Z1231⟩,⟨Z2158,Z6144,Z2158,Z2158⟩,⟨(R (R Z2996 u106 106) u124 124),Z7142,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z300,Z4567,Z300,Z300⟩,⟨Z1412,(R Z5570 u106 106),Z1412,Z1412⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨Z3260,Z7641,Z3260,Z3260⟩⟩,⟨⟨Z595,(R (R (R Z5005 u12 12) u32 32) u106 106),Z595,Z595⟩,⟨Z1643,(R Z5719 u32 32),Z1643,Z1643⟩,⟨(R u113 Z2558 113),Z6632,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3563,Z7785,Z3563,Z3563⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5158 u14 14) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1855 104),Z5974,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2796,(R Z6855 u64 64),Z2796,Z2796⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4306 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R (R Z5413 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2223,Z6212,Z2223,Z2223⟩,⟨(R Z3047 u124 124),Z7233,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4658 u106 106),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u29 Z1477 29),(R Z5604 u32 32),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6476,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3314,Z7671,Z3314,Z3314⟩⟩,⟨⟨Z715,(R (R Z5047 u12 12) u48 48),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5754 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z6674,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3637,(R Z7839 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z1124,(R (R Z5314 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨Z2844,Z6896,Z2844,Z2844⟩,Z3876⟩⟩,⟨⟨⟨Z141,(R Z4379 u32 32),Z141,Z141⟩,⟨Z1347,(R Z5476 u48 48),Z1347,Z1347⟩,⟨(R u60 Z2256 60),Z6270,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7347,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z491,(R (R (R (R Z4905 u12 12) u14 14) u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1498 93),(R Z5643 u48 48),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),Z6520,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,Z7702,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5086 u14 14) u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R Z5800 u106 106),Z1789,Z1789⟩,⟨(R (R Z2680 u84 84) u124 124),Z6726,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3708⟩,⟨⟨Z1148,(R (R Z5336 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6050,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u104 Z2876 104),Z7003,(R u104 Z2876 104),(R u104 Z2876 104)⟩,(R (R Z4078 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4167 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1196,(R (R (R Z5367 u20 20) u32 32) u84 84),Z1196,Z1196⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z6100 u64 64),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2946,Z7121,Z2946,Z2946⟩⟩,⟨⟨Z281,(R Z4531 u32 32),Z281,Z281⟩,⟨Z1393,(R (R Z5535 u32 32) u106 106),Z1393,Z1393⟩,⟨(R u109 Z2316 109),Z6402,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R Z7511 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z547,(R Z4965 u12 12),Z547,Z547⟩,⟨(R u29 Z1568 29),Z5694,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z6574,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,Z7756,Z3500,Z3500⟩⟩,⟨⟨Z982,(R (R Z5133 u14 14) u48 48),Z982,Z982⟩,⟨(R Z1841 u40 40),(R Z5865 u48 48),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2776,Z6826,Z2776,Z2776⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4272 u20 20) u32 32) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1251 u72 72),(R (R (R Z5397 u20 20) u84 84) u106 106),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2162,Z6154,Z2162,Z2162⟩,⟨(R u60 Z3004 60),Z7155,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4587,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1440,Z5586,Z1440,Z1440⟩,⟨(R u109 Z2357 109),(R Z6448 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,Z7647,Z3293,Z3293⟩⟩,⟨⟨Z605,(R (R Z5011 u12 12) u32 32),Z605,Z605⟩,⟨Z1654,(R Z5724 u32 32),Z1654,Z1654⟩,⟨(R u49 Z2578 49),Z6644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3574,Z7794,Z3574,Z3574⟩⟩,⟨⟨Z1101,(R Z5163 u14 14),Z1101,Z1101⟩,⟨Z1859,Z5982,Z1859,Z1859⟩,⟨(R u103 Z2819 103),Z6867,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4315,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R Z5426 u48 48),Z1316,Z1316⟩,⟨Z2231,Z6224,Z2231,Z2231⟩,⟨Z3051,Z7241,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z440 65),Z4678,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,Z6484,Z2467,Z2467⟩,⟨Z3318,Z7679,Z3318,Z3318⟩⟩,⟨⟨(R Z721 u80 80),(R Z5053 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1734,(R Z5768 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2617 113),Z6682,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,Z7844,Z3644,Z3644⟩⟩,⟨⟨Z1132,(R (R (R Z5320 u20 20) u84 84) u106 106),Z1132,Z1132⟩,⟨(R Z1947 u40 40),Z6018,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6975,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨Z182,(R Z4428 u32 32),Z182,Z182⟩,⟨Z1353,(R Z5492 u106 106),Z1353,Z1353⟩,⟨Z2277,Z6280,Z2277,Z2277⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7367,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z502,(R (R (R Z4916 u12 12) u14 14) u48 48),Z502,Z502⟩,⟨(R u29 Z1509 29),Z5649,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6534,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3412,Z7720,Z3412,Z3412⟩⟩,⟨⟨(R Z907 u20 20),(R Z5093 u14 14),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1808 103),(R Z5807 u48 48),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),Z6739,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3718⟩,⟨⟨Z1161,(R (R Z5342 u20 20) u84 84),Z1161,Z1161⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6062,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u104 Z2880 104),Z7019,(R u104 Z2880 104),(R u104 Z2880 104)⟩,(R (R Z4095 u12 12) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27890 ok27890)
