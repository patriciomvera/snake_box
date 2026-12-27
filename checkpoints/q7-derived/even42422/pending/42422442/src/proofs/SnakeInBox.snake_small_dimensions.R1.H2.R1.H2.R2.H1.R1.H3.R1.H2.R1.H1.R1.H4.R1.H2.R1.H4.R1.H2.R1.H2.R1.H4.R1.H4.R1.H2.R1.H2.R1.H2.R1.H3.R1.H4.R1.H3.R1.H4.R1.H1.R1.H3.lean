import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s12984 : Store4 := (node (node (node (node (node (lf 57349) (lf 48933166964745) (lf 3375425) (lf 7527172396562072010796)) (node (lf 148437156880390) (lf 102762089264516544363790356) (lf 89620398735384) (lf 954875276826345536)) (node (lf 1351843) (lf 106994141370981130044981282) (lf 1008918473160097859) (lf 936857580050448454)) (node (lf 134152768102564) (lf 16443416757) (lf 774704902110019612) (lf 134152768102564))) (node (node (lf 1409359877) (lf 7181279307) (lf 3424599) (lf 123151745204270)) (node (lf 86321931657363) (lf 135254360342726) (lf 85766403702812) (lf 1008918475173527628)) (node (lf 12416589991) (lf 7047258149) (lf 8264843990133075312664) (lf 12416589991)) (node (lf 12416622745) (lf 1720444884563640414) (lf 810733699129049116) (lf 12416622745))) (node (node (lf 4764852231) (lf 8707800064226900869260) (lf 3375473) (lf 900818886352879668)) (node (lf 1761433) (lf 12765570287955020955674) (lf 918828892922937388) (lf 114355115524104)) (node (lf 90673421184014633310388236) (lf 16040911015) (lf 954846689523777560) (lf 90673421184014633310388236)) (node (lf 4362575929) (lf 3293449) (lf 1008892084880932892) (lf 4362575929))) (node (node (lf 10537246859) (lf 15101206733) (lf 3383707) (lf 123151745286198)) (node (lf 1286173) (lf 15101305045) (lf 123156241842230) (lf 140748629147686)) (node (lf 3288719405) (lf 1067481769849749676) (lf 954846689523925016) (lf 3288719405)) (node (lf 117111747322053) (lf 3162407) (lf 954857684640055340) (lf 117111747322053)))) (node (node (node (lf 1106053) (lf 57730333745221) (lf 3547567) (lf 8265060173910305767468)) (node (lf 13960085644) (lf 117112149942421) (lf 918817891968114712) (lf 963886874261880896)) (node (lf 10773348927598900822020) (lf 1876131) (lf 116556688949315) (lf 1044949469739286608)) (node (lf 65424767508519) (lf 65427854778423) (lf 7895981168451274506268) (lf 65424767508519))) (node (node (lf 2483200005) (lf 1679437) (lf 3391835) (lf 117653516058670)) (node (lf 117108525703317) (lf 53332287348761) (lf 918820090991370268) (lf 792724797103849499)) (node (lf 15637815461) (lf 15638241445) (lf 774702703086764056) (lf 15637815461)) (node (lf 499739) (lf 1720444884563640414) (lf 810733703289798684) (lf 499739))) (node (node (lf 1188963496369373188) (lf 16040681671) (lf 3252619) (lf 954862082686713908)) (node (lf 1253401) (lf 14765670602) (lf 10939269166) (lf 1108015258624950280)) (node (lf 97318390243469) (lf 1908937) (lf 810731500105793560) (lf 97318390243469)) (node (lf 581699) (lf 3244303) (lf 900805695837372444) (lf 581699))) (node (node (lf 10537246853) (lf 1843409) (lf 3506559) (lf 1008916274136809526)) (node (lf 10537304204) (lf 14832803997) (lf 112155286855744) (lf 1153022671488221232)) (node (lf 3691421747) (lf 16040935654) (lf 8265042148516679974936) (lf 3691421747)) (node (lf 8412670170696942895236) (lf 3391789) (lf 8264952087519248678956) (lf 8412670170696942895236)))) (node (node (node (lf 1204359) (lf 48933703852041) (lf 3375437) (lf 963864886713696300)) (node (lf 10109185075051814354963) (lf 1761367) (lf 1008895936929988632) (lf 117656200593472)) (node (lf 30239724199943) (lf 1990891) (lf 6346382606463792283672) (lf 140753326932056)) (node (lf 35737953558581) (lf 17248985273) (lf 85765531222044) (lf 35737953558581))) (node (node (lf 11074183301) (lf 100344827939107644646129676) (lf 3318163) (lf 1008916274136809518)) (node (lf 117108525670533) (lf 53332287234073) (lf 1008895937198424092) (lf 135247849783323)) (node (lf 1044936280432230564) (lf 7449944167) (lf 7895981166252251250712) (lf 1044936280432230564)) (node (lf 4362575917) (lf 3449251) (lf 954848888547098652) (lf 4362575917))) (node (node (lf 1188989885655097348) (lf 15973613766) (lf 3375485) (lf 8265042163909842763828)) (node (lf 3825410057) (lf 794717) (lf 98966985769012) (lf 17180590094)) (node (lf 129753983254668) (lf 7315742765) (lf 83567179120664) (lf 129753983254668)) (node (lf 1630403) (lf 3391773) (lf 918820094346887196) (lf 1630403))) (node (node (lf 13758603405) (lf 15101206729) (lf 734172511369134104) (lf 112158642372662)) (node (lf 4362313753) (lf 8523620447) (lf 123151745310784) (lf 9076861030542101807152)) (node (lf 29140480991253) (lf 1657385143260479536) (lf 8265060162915189489688) (lf 29140480991253)) (node (lf 15503794375) (lf 3457327) (lf 1008900880973873196) (lf 15503794375)))) (node (node (node (lf 1335443) (lf 128106595147973) (lf 3391829) (lf 4295409710)) (node (lf 46731190542357) (lf 12618104422856315822162) (lf 89620667023388) (lf 1008916276150272072)) (node (lf 126455045701766) (lf 8929278100447367282850) (lf 702645109048705048) (lf 1153052362329145452)) (node (lf 1405154423445291032) (lf 208914994790460) (lf 954848888547033116) (lf 1405154423445291032))) (node (node (lf 1006706695) (lf 114912724033677) (lf 3514795) (lf 1008922871206674478)) (node (lf 7822230218758660702340) (lf 761883) (lf 94568939110444) (lf 1062946276330831880)) (node (lf 24741897609229) (lf 7449927719) (lf 83566507966488) (lf 24741897609229)) (node (lf 499765) (lf 3178761) (lf 900805692213428252) (lf 499765))) (node (node (lf 42334217805837) (lf 5436448841) (lf 3473789) (lf 109955995140150)) (node (lf 12349284500) (lf 6241820701) (lf 1008905279020490804) (lf 9076861015148939018260)) (node (lf 61026049777679) (lf 7315497005) (lf 1008889885857595416) (lf 61026049777679)) (node (lf 55531042086981) (lf 3178785) (lf 8265105201110486532124) (lf 55531042086981))) (node (node (lf 7527046286980775231620) (lf 1744981) (lf 89620398587928) (lf 954873077803057216)) (node (lf 158336117080088) (lf 6510288977) (lf 963880277192015939) (lf 8707800059272789360708)) (node (lf 64324987297813) (lf 7852679253) (lf 963853891597418520) (lf 64324987297813)) (node (lf 48933703852103) (lf 3359035) (lf 954857684640202796) (lf 48933703852103))))) (node (node (node (node (lf 90117) (lf 57729259986953) (lf 3408193) (lf 8265042159511796252716)) (node (lf 14027202701) (lf 102762974726248130400632852) (lf 83567380529176) (lf 963882476215304256)) (node (lf 1368227) (lf 1892581) (lf 112158642372675) (lf 8560226107782356140102)) (node (lf 134152768102548) (lf 1103514964915290292) (lf 7379472334386467536924) (lf 134152768102548))) (node (node (lf 2483101701) (lf 5167996939) (lf 3490135) (lf 8456159278)) (node (lf 99516339626131) (lf 53332287348821) (lf 89620667170844) (lf 963886876946251860)) (node (lf 15637815463) (lf 7852564549) (lf 702645113209454616) (lf 15637815463)) (node (lf 1515673) (lf 210015244697710) (lf 7527082315773431414812) (lf 1515673))) (node (node (lf 4765048839) (lf 8707854109071898132620) (lf 3408241) (lf 1008905279020384308)) (node (lf 1761427) (lf 1810643) (lf 963864884029186092) (lf 1044949469739221000)) (node (lf 90673421238059478307651596) (lf 15503777959) (lf 963853888912736280) (lf 90673421238059478307651596)) (node (lf 4362543153) (lf 3178765) (lf 85770363207708) (lf 4362543153))) (node (node (lf 11610988683) (lf 1712333) (lf 3408255) (lf 8456241206)) (node (lf 1946329101) (lf 15101305037) (lf 123151745310774) (lf 9076861025044543668262)) (node (lf 4362477615) (lf 130307430383788) (lf 963853888912883736) (lf 4362477615)) (node (lf 8412670172896167502018) (lf 3227943) (lf 963864884029014060) (lf 8412670172896167502018)))) (node (node (node (lf 1204357) (lf 48933166948361) (lf 3195205) (lf 918828890439909420)) (node (lf 13960085644) (lf 121510330671253) (lf 954852741401444376) (lf 1008922871206674496)) (node (lf 12148121765) (lf 1990887) (lf 1008923970718318659) (lf 1062963868517204048)) (node (lf 65424633258023) (lf 16577781975) (lf 8264916049926136627228) (lf 65424633258023))) (node (node (lf 10000375941) (lf 44535388921925) (lf 3440987) (lf 123151745286190)) (node (lf 99516071190661) (lf 53332287332425) (lf 954852741669879836) (lf 1098975073886666779)) (node (lf 15637880997) (lf 15906676933) (lf 7379472332187444281368) (lf 15637880997)) (node (lf 417819) (lf 2105568) (lf 85766202376220) (lf 417819))) (node (node (lf 1188989884648439812) (lf 130855844004038) (lf 3449251) (lf 963869282075672628)) (node (lf 1677893641) (lf 1810525) (lf 4496818222) (lf 140753326931976)) (node (lf 96768634421388) (lf 16040960235) (lf 7527082313574408159256) (lf 96768634421388)) (node (lf 614467) (lf 3391763) (lf 7822338307344378200092) (lf 614467))) (node (node (lf 11610988677) (lf 123709085556937) (lf 3539327) (lf 109959619084342)) (node (lf 120956816359564) (lf 14832738461) (lf 116553870237760) (lf 1062946276331159600)) (node (lf 1482805) (lf 7449944145) (lf 900803496814116888) (lf 1482805)) (node (lf 8412670172895966150788) (lf 3457325) (lf 94562295398444) (lf 8412670172895966150788)))) (node (node (node (lf 1335431) (lf 57729796874249) (lf 3457357) (lf 1008900882987483180)) (node (lf 1220755) (lf 65427317923927) (lf 1008889885857701912) (lf 123153758814272)) (node (lf 56628540203047) (lf 1925315) (lf 702645107840745496) (lf 140753461166168)) (node (lf 31339772813337) (lf 16443580601) (lf 85766202310684) (lf 31339772813337))) (node (node (lf 13221666949) (lf 114912724082885) (lf 3375457) (lf 963882476215304238)) (node (lf 117110136348821) (lf 12691792317210438467608) (lf 1008892084880957468) (lf 17180590107)) (node (lf 3154485291) (lf 7047274567) (lf 8264916047727113371672) (lf 3154485291)) (node (lf 4362575901) (lf 3482023) (lf 963856087936057372) (lf 4362575901))) (node (node (lf 1006739467) (lf 15973564614) (lf 3391869) (lf 8265060178308352278580)) (node (lf 5972893705) (lf 6510321693) (lf 98960543318068) (lf 1108015258624950286)) (node (lf 26941189316623) (lf 893005) (lf 900803493190090776) (lf 26941189316623)) (node (lf 1663171) (lf 3440925) (lf 7896161312436369653788) (lf 1663171))) (node (node (lf 13758734477) (lf 5839167571) (lf 702645109250031640) (lf 1008923970718318646)) (node (lf 6509797401) (lf 8523604055) (lf 8456241187) (lf 1153051258790969392)) (node (lf 64324987412517) (lf 1657385143260282928) (lf 918817895323631640) (lf 64324987412517)) (node (lf 8486466154191170060422) (lf 3424565) (lf 94566456148012) (lf 8486466154191170060422)))) (node (node (node (lf 7158066364012550996100) (lf 128107132035269) (lf 3424597) (lf 109955995058222)) (node (lf 46732801155093) (lf 12618104422856248672326) (lf 85766403637276) (lf 8265096220299510841420)) (node (lf 11879637157) (lf 1876069) (lf 7379400274593406222360) (lf 9076897092324469669996)) (node (lf 1405158271937314840) (lf 208914994659388) (lf 963856087935991836) (lf 1405158271937314840))) (node (node (lf 2617319431) (lf 121509793800333) (lf 3309923) (lf 1008923970718318638)) (node (lf 7822230220957683957892) (lf 778315) (lf 810742501865848876) (lf 936857579513495560)) (node (lf 26941055082509) (lf 6912794663) (lf 83567179055128) (lf 26941055082509)) (node (lf 4094009373) (lf 3211529) (lf 918820090991345692) (lf 4094009373))) (node (node (lf 9887652997285959254020) (lf 6510223437) (lf 3506557) (lf 112155286831158)) (node (lf 237595) (lf 761933) (lf 4496818230) (lf 9003083046053221351444)) (node (lf 11142328842871013457958) (lf 130307833233612) (lf 83571339870232) (lf 11142328842871013457958)) (node (lf 46734412128261) (lf 3211553) (lf 963856090620674076) (lf 46734412128261))) (node (node (lf 148435076464646) (lf 64327403610181) (lf 810737553325326360) (lf 963880277192015936)) (node (lf 1335331) (lf 12986944728738600517712) (lf 109959619084355) (lf 140750642413636)) (node (lf 93091568025198314593337364) (lf 7852679221) (lf 1008889887871205400) (lf 93091568025198314593337364)) (node (lf 57729796874311) (lf 3391803) (lf 963864884029161516) (lf 57729796874311))))) (node (node (node (node (lf 90119) (lf 57729796874309) (lf 3506497) (lf 900814491930394668)) (node (lf 1441932) (lf 102762974726246480931749908) (lf 900803493190197272) (lf 1008918473160097856)) (node (lf 1351717) (lf 1925349) (lf 963886874261880899) (lf 1044943972181147718)) (node (lf 134152566636692) (lf 2023543) (lf 7527046286976412385308) (lf 134152566636692))) (node (node (lf 4630585349) (lf 1679563) (lf 3277145) (lf 112155286831150)) (node (lf 86321931657349) (lf 48934106603545) (lf 85766403784732) (lf 5905801224)) (node (lf 15637880999) (lf 7852564517) (lf 774702701878804504) (lf 15637880999)) (node (lf 499763) (lf 210015244697694) (lf 7822230220953321111580) (lf 499763))) (node (node (lf 1630343) (lf 8707854109071898083468) (lf 3457393) (lf 900818886352961588)) (node (lf 1761415) (lf 1810635) (lf 1008900885470511148) (lf 127550328864776)) (node (lf 90673421238057828838834188) (lf 1908841) (lf 1008889885857529880) (lf 90673421238057828838834188)) (node (lf 1441187618913452080) (lf 3195149) (lf 7527172387765978988572) (lf 1441187618913452080))) (node (node (lf 13758472331) (lf 15101206729) (lf 3441023) (lf 954873077803057206)) (node (lf 85837127663780156267462668) (lf 15101304989) (lf 109955995164736) (lf 1153051258119880742)) (node (lf 4362477613) (lf 1957999) (lf 1008889885857677336) (lf 4362477613)) (node (lf 7822338331541218279556) (lf 3309863) (lf 1008900880973807660) (lf 7822338331541218279556)))) (node (node (node (lf 1335429) (lf 57729259970569) (lf 3162439) (lf 8265096202707324796972)) (node (lf 1704112) (lf 134704470204565) (lf 954846689523949592) (lf 116556688949312)) (node (lf 99517413499013) (lf 1892547) (lf 117656200593475) (lf 9076861048134287851600)) (node (lf 1396180759429439538) (lf 135805928259798) (lf 774704906270769180) (lf 1396180759429439538))) (node (node (lf 11074117765) (lf 100344827939109294114947140) (lf 3473755) (lf 8456241198)) (node (lf 117110136316053) (lf 53332287332377) (lf 954848888547205148) (lf 107758045659163)) (node (lf 15637881009) (lf 16443547845) (lf 7527046284777389129752) (lf 15637881009)) (node (lf 1414163271698956314) (lf 3187075) (lf 900805692213346332) (lf 1414163271698956314))) (node (node (lf 9740205143286557491204) (lf 13960298694) (lf 3187075) (lf 1008905279020466228)) (node (lf 31337759285257) (lf 6510321749) (lf 123156241842222) (lf 140746884317196)) (node (lf 129754184655012) (lf 16040943819) (lf 8264952076524132401176) (lf 129754184655012)) (node (lf 680003) (lf 3195157) (lf 7896125283639350624284) (lf 680003))) (node (node (lf 13758472325) (lf 14027432137) (lf 89620398759960) (lf 963882476215304246)) (node (lf 14765236372) (lf 1008927826794610844) (lf 117653516083264) (lf 140749300236336)) (node (lf 31339638579237) (lf 7449944113) (lf 7822338305145354944536) (lf 31339638579237)) (node (lf 12027736542807803314182) (lf 3506477) (lf 900814488306368556) (lf 12027736542807803314182)))) (node (node (node (lf 1204363) (lf 57730333745161) (lf 3490125) (lf 98960341893166)) (node (lf 1220629) (lf 103367511432038939215151174) (lf 89620399243288) (lf 8265060189303468556360)) (node (lf 10847144907794593103878) (lf 1925283) (lf 6641530511643681980440) (lf 9076861061328427384936)) (node (lf 35737953558553) (lf 135256306679992) (lf 900805692213280796) (lf 35737953558553))) (node (node (lf 13221798021) (lf 112713566560397) (lf 3408225) (lf 1008918473160097838)) (node (lf 6641530511650192507012) (lf 778333) (lf 89620667678748) (lf 1108015258624950299)) (node (lf 7181017131) (lf 7047274535) (lf 774702707247513624) (lf 7181017131)) (node (lf 532541) (lf 3514795) (lf 1008892084880850972) (lf 532541))) (node (node (lf 13557137547) (lf 1712209) (lf 3416479) (lf 8265096207105371308084)) (node (lf 5973155865) (lf 6241820749) (lf 963869282075697204) (lf 140753326931982)) (node (lf 61026184060943) (lf 892973) (lf 918817891968008216) (lf 61026184060943)) (node (lf 1728707) (lf 3490077) (lf 8265096193911231774748) (lf 1728707))) (node (node (lf 95118293049477) (lf 14430150867) (lf 774708756306296856) (lf 123153758814262)) (node (lf 6510092317) (lf 1843297) (lf 10939777088) (lf 9076861034940148318264)) (node (lf 31339638464533) (lf 16443662547) (lf 954846692342661144) (lf 31339638464533)) (node (lf 1646665) (lf 3424567) (lf 900814488306450476) (lf 1646665)))) (node (node (node (lf 1089541) (lf 127557309112518) (lf 3359063) (lf 112155286749230)) (node (lf 46732801187861) (lf 14430134471) (lf 810737553593761820) (lf 8265105227498765598796)) (node (lf 12416508069) (lf 7852597349) (lf 7526974227183351070744) (lf 1153056760375722092)) (node (lf 12416622745) (lf 208914457788476) (lf 1008892084880785436) (lf 12416622745))) (node (node (lf 4764803079) (lf 8707854109071898132676) (lf 3309929) (lf 117656200593454)) (node (lf 1253523) (lf 778267) (lf 94568939257900) (lf 108857557303304)) (node (lf 59926403915789) (lf 16577847527) (lf 900803493190025240) (lf 59926403915789)) (node (lf 499757) (lf 3227913) (lf 954848888547180572) (lf 499757))) (node (node (lf 9887797112474035109892) (lf 6510223433) (lf 3539325) (lf 116553870213174)) (node (lf 221203) (lf 6241755165) (lf 112155286855734) (lf 8707655926492527198244)) (node (lf 1450033) (lf 130307833233580) (lf 900803493190172696) (lf 1450033)) (node (lf 97926681079912863791333380) (lf 3244321) (lf 1008892086894460956) (lf 97926681079912863791333380))) (node (node (lf 1215997189164187654) (lf 48933972254741) (lf 89620398653464) (lf 1008916274136809536)) (node (lf 303139) (lf 15101296848) (lf 954875276826345539) (lf 9076861041537218084932)) (node (lf 134702322458773) (lf 7852564533) (lf 774704900902060060) (lf 134702322458773)) (node (lf 44535120453641) (lf 3506491) (lf 1008900880973955116) (lf 44535120453641))))) (node (node (node (node (lf 77978150488493595035746308) (lf 44535120437257) (lf 3522881) (lf 7896125292435443646508)) (node (lf 1704076) (lf 134704470319301) (lf 918823944382414872) (lf 112158642372672)) (node (lf 29140078338053) (lf 1990885) (lf 1008922871206674499) (lf 9076861042636729712710)) (node (lf 31339772796967) (lf 69826975031351) (lf 7822194192156302082076) (lf 31339772796967))) (node (node (lf 2483134469) (lf 1663115) (lf 3359067) (lf 116553870213166)) (node (lf 99516339658901) (lf 53332287348809) (lf 900805692213452828) (lf 792723697592205339)) (node (lf 12416589989) (lf 15638241477) (lf 774702702415675416) (lf 12416589989)) (node (lf 499755) (lf 210015244632158) (lf 8264952078723155656732) (lf 499755))) (node (node (lf 13356032135) (lf 16040730823) (lf 3482023) (lf 918833285130879028)) (node (lf 117657945915526) (lf 1728715) (lf 1008900880973979692) (lf 17180590088)) (node (lf 90673421238059478307602444) (lf 1621353597059760200) (lf 83571339804696) (lf 90673421238059478307602444)) (node (lf 565315) (lf 3162383) (lf 8265042150715703230492) (lf 565315))) (node (node (lf 95118293049483) (lf 1712329) (lf 3473791) (lf 963880277192015926)) (node (lf 121506572181645) (lf 14832804045) (lf 112161125400640) (lf 8707691961886615994416)) (node (lf 1450157) (lf 8523735087) (lf 83571339952152) (lf 1450157)) (node (lf 8412634141899923931268) (lf 3375405) (lf 810742495222071340) (lf 8412634141899923931268)))) (node (node (node (lf 1138823) (lf 57730333810761) (lf 3293511) (lf 8265105209906579554348)) (node (lf 13960085644) (lf 1098999269653364932) (lf 963853888912908312) (lf 1008923970718318656)) (node (lf 8412526040113556504708) (lf 1892515) (lf 123153758814275) (lf 1108015258624950360)) (node (lf 1515577) (lf 17248985321) (lf 810733698323693596) (lf 1515577))) (node (node (lf 13221601413) (lf 100344827939109294114947084) (lf 3490139) (lf 963880277192015918)) (node (lf 99516339626117) (lf 48933972287513) (lf 963856087936163868) (lf 108857557303323)) (node (lf 101166882275492) (lf 15369543845) (lf 7822194189957278826520) (lf 101166882275492)) (node (lf 4362575925) (lf 3293443) (lf 918820090991263772) (lf 4362575925))) (node (node (lf 1188989885655097350) (lf 15973613770) (lf 3219847) (lf 98964502741044)) (node (lf 48929945329673) (lf 6510321741) (lf 123151745310766) (lf 9076861010750892507148)) (node (lf 1062946280693858444) (lf 1941613) (lf 810731504266543128) (lf 1062946280693858444)) (node (lf 1614019) (lf 3375389) (lf 8265060165114212745244) (lf 1614019))) (node (node (lf 11611119757) (lf 15101206733) (lf 123156241842243) (lf 1008918473160097846)) (node (lf 14765236364) (lf 6510338135) (lf 123156241842240) (lf 9003074054247129382960)) (node (lf 64325255864371) (lf 7047094321) (lf 7896125281440327368728) (lf 64325255864371)) (node (lf 14430052551) (lf 3359023) (lf 963864884029079596) (lf 14430052551)))) (node (node (node (lf 1335435) (lf 114912455614661) (lf 3375445) (lf 1008905279020367918)) (node (lf 29139004497941) (lf 12617996333166656897094) (lf 83571339976728) (lf 918844283602698312)) (node (lf 10847144912192639614982) (lf 1990819) (lf 702645108377616408) (lf 9076870070726705397868)) (node (lf 35737953542169) (lf 208914994790492) (lf 918820090991198236) (lf 35737953542169))) (node (node (lf 1105927) (lf 121510062301381) (lf 3490145) (lf 963886874261880878)) (node (lf 7822122132367603810436) (lf 761931) (lf 85770363232284) (lf 140753326931995)) (node (lf 1417261) (lf 7449927751) (lf 810731499300438040) (lf 1417261)) (node (lf 4094074925) (lf 3547567) (lf 85770363125788) (lf 4094074925))) (node (node (lf 1155085) (lf 53331750395977) (lf 3441021) (lf 1008905281033994292)) (node (lf 48932092846089) (lf 761941) (lf 1008905283517022260) (lf 8781713109969049321492)) (node (lf 25841409253391) (lf 7315497005) (lf 963853888912801816) (lf 25841409253391)) (node (lf 46734412161093) (lf 3522845) (lf 954848891365916700) (lf 46734412161093))) (node (node (lf 112711552966797) (lf 8929188018558074372242) (lf 774702703288090648) (lf 918844280247222336)) (node (lf 6510092313) (lf 6510338137) (lf 8456265792) (lf 936856480538820676)) (node (lf 64325255864357) (lf 2007157) (lf 8265105198911463276568) (lf 64325255864357)) (node (lf 40136939708425) (lf 3277113) (lf 918828887084367916) (lf 40136939708425)))) (node (node (node (lf 872488965) (lf 127557309112516) (lf 3408215) (lf 117653515976750)) (node (lf 83418980840616371656237060) (lf 16577650887) (lf 810733699330375708) (lf 963882478899740748)) (node (lf 15637733541) (lf 7047258181) (lf 7895909108658213191704) (lf 15637733541)) (node (lf 1515701) (lf 1711431637323710524) (lf 85770363060252) (lf 1515701))) (node (node (lf 2617368583) (lf 8117504253868195217548) (lf 3285391) (lf 123153758814254)) (node (lf 1253511) (lf 680011) (lf 94562496806956) (lf 1044943972181000200)) (node (lf 90673421238059478307651620) (lf 16040911047) (lf 918817891967942680) (lf 90673421238059478307651620)) (node (lf 499741) (lf 3260681) (lf 963856087936139292) (lf 499741))) (node (node (lf 9887797121270128132100) (lf 14027432137) (lf 3359103) (lf 117653516058678)) (node (lf 221195) (lf 761885) (lf 116553870237750) (lf 9076861023945032040484)) (node (lf 35737416622125) (lf 130307833036972) (lf 918817891968090136) (lf 35737416622125)) (node (lf 97926681115941660810297348) (lf 3195173) (lf 94561624244268) (lf 97926681115941660810297348))) (node (node (lf 148437156880394) (lf 102762974726248130400632900) (lf 83567380447256) (lf 109959619084352)) (node (lf 319523) (lf 843877) (lf 963882476215304259) (lf 1153051260133146692)) (node (lf 101167217803412) (lf 7852433461) (lf 774704901438930972) (lf 101167217803412)) (node (lf 57730333745223) (lf 3522875) (lf 94566456229932) (lf 57730333745223))))))
set_option maxRecDepth 524288 in
private def p12984 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd14364870f01ae0104218821f05120e0a020c003048e1c341df84230776102c14881ef0566096c0ee81090df900761dc82050d92080c3b340038da6000c38a80410dbe0c84026801d0d9e1c5c19886c9023b047408ac01f0072012a020c70f022a0ee4102804d00061c5438b836b0e1a048c36980410e0d045602686c9022a0002091c1550dfa085c0914155878210f438b80030e2a0cc4104412380061c5438b83c1087a0134198832f0e3e00d411b823303d20d1c0018715063a1c6c14382c8807b00f4364404d8d92000c01e8714803b000c38a86c9003a00f610a870e803b1b2400e80390da5007608a80030e2a00f436f8321003a1c5c19886c9009a04761e08724822b048c364405f823a1bd201ec6d300be00f4378405f8e2e000c1b68714807b1b2401c801d00961b2401c80030e2a1c5c1dc83e102361b8c0ac8436803b007438386c9004a1bf401186df065e00f40aa870c807b085c02f401d8e2e000c38a83310d9200f40f6840d081e007421e811506d61c3208ac0030e2a1b24011802500421b7c37e86d9065e08e40f5828d0e1e045438d41558e2e000c1b5871482770c9c10d805e821300cc1f1405f805e073a01dc7550d91000e01d86f10e2e1b2436980030dea017c1f08109024a1b8a02fc0030dea0554364803b0de200e41dc83c30096012419486cf00a6017c22a86d880bf0ca436781f50d92017c23086fc80bf055419380330256079c36f82290276017a194c1f50d92115436c802b06521bf43878211064e1132194c4610d910556364802302561b7a001c6c900761bc438b844f0d9e1d1c00e80030046009436f86fd06521c3c06b8155077200040fa8211089b073c38641558d92055401c844c8e8f1b2401d86f10e2e00e43a383bb077210941f081090dc6047c38ec71d0dbe0e3c096871a82130ce4084412d82ee04b23abc38f0e39113e364803b0de21c5c0aa8039003e014c22787478d92012406b870e8e5f0ce400f872e825b0c9407e412381a61c3a01dc12d0dea1d1c38b81230dc60ce4364803b02521b7c3ab80ff02b21b4a3abc6c900461d8a3aac2110e1d1d1e06886c887270e4c38d472f82b2012c3a380fe88c3082c3874455819e1b22227c44d0771033e067870e889308640f3436f86de1bc2223c41b058109f613a82c883bf09f40ef436f86de0db438682470e2d091609187148483029c040c2eb01d901fe12082c504890016040800500fd10ee14681ea863f0c7c1a343e3851a0f8a21cc03f0ec910de19a80fe88630cfc0f943c981fe0f24040442f858e0932216c061003510ae3b882fc88531dbc17e4409837a1cba0e7c1cf0ee904560ff8756821300ec0a940fd81fa0422072c0db01c903fe07f811487af10241eb43af88720eba213c439086d105621c8414800f10c4003440f8862103a209c447082506b622a81ac81231154048404f88aa013a1e5c46107950f7622483dc878b113c1e2430188760c02160c42b05810fee21682c08797109c16043af885e0b020d6c429058102461fd81ac809f0f2c0484007875e001a020c041009d1d2617282fc84ef04043aa404380861d22087c101021d07960e781e483d7073c0f541f383a207ca0eac1d504ed079e0e781e683c7073c0f14119808e046238fc1cf0e3d1dd611c81e68ee702f400d4771858a093a1fec2c1035a0ff4217476f858a09321eac3d5035a0ff621c83fc8edb0894121441988aa10623b5c0d300011da617a83aa85130a2c14441df838e077a08bc0ff022d1d9e19981ec8ecb0cd40a94757863a1d5a3b1c7470091113603e83c7889a0f1a1fcc46107f206b20a9c0ff02a507a60e781e88ec30ba40754337858e0a8211ac225049d014611d82350511013e19b81ec8003013c000805082a7054c08a4725887a0d1a191c31106d109ee0e3832304f6077a1f1c1cf0e490f0621883c0805303f401443c987c611241e4475f84d20bf23aec1ef05411d6e112824c86c70b8417e435f86c60c141af475988b20fae22383ea8eaf0ccc1a34755865e043a144c28905911d4e181830506d11d4604980b88e9f0b8c17e474d839e0b8417181ea87ff11ac0d6840907fd1d2e0c6844b88ca0fd622583f48e8b073c19681eb05d20a34076440d807a1d121d6c3b9075a10340f64749867607b60e481ec8683040c1a083188e8f0f841dc43df87be113c1dd4745839207b4025840d089a0ee23a1c27f0e83115c20dc44b08351cfe0da8398840b113420641dd838e0c7c10281dc86eb0dd4164402982ea0c84014810884130c7c10483468e7b06f41ac839c8e470b6c1a987228e771c84219443f8126031a1fbc43f07ed0f3622783cc8e3f0cbc01a81e6884b113c1ef4423887e1092135c26b05f90d0e174871e8233040c1a181188817113c205441d88c210721f4c45507d1108621c842287630ec421047398692087a03bc2eb00ed117e0d180d8888b11141b943f387e6112c22b444588be118422043b387661112396c1bb0e591cde390845087a311541e847358e560712399c10b02951cc613982988e5f0d540a1472d85be0d541ce472b88a6100a394c0a701d91c9e05680d88e4b0cb40f443e1889a0f82203c46b038a0ede1db840687e3111c1f843ef88c20fba391c373073a110c229c45508a51c86230845e80ef01dc07743b5876a0f5238fc0a901d9) (ReplayFast.packedGroup 6 0x1882159c1b507390a7605f801a853304cc0db809082e70fa40488173027d0a2e15c839c84370d4c10d418d83260632144c37f05ae026c024427b85e609ea143c1b9026d0a0e181836880770d9c179803a84ff0e1c3a58038805b00b4015817e84fb1d641cc41458eb2051213dc387075109de13a825185ce0784147418b85e60e1c01c82a504e603f2089c251073904461f7818a8213044c088810884a30ad41d3424b815e01d4074424988a21c8401c4247858a094a122c1ef0495090e2318038847b0bcc068423b854a1cc211cc33d071908de0f782508317062c0ad4233817e1dca117c355026604fa082c10502fd08ae17682c88147028c057801a842f0b9c10b421b86aa182210cc2db05be173a00ac015018d085e0f0823c841b0fac0bd413786a604da104c3550de5066615b8198840f00fc39741f785de07da027c0dd009d03fe16b80fe808f0ba402341e9865a07a201cc2f3007108160378154830f01c40c3418b8e420e9c1d182bd03160fe20fbc2a30e6101361b38163009907d617580ee83db06a41fd41e9806610ea0efc2e7044a09f20eec2df037e0e720e7c31506c104c60808103026106760ce817e83830d3416441a78186031400d419b85e2036c16981ac828f0bbc17886908283051c0d3814082f706c40af817a83330afc1158280830f02a43b0417d859e014439e417b8266050a0bcc057010d0336066839c82eb11941d2417182c204cc1ab80590285045608a845682af05b41fc4155814e03a20a9c3530293096c0264121837600a41bf83d708ba048209dc30b064504de16d839c804304cc010405382c2014a095c3f907ce04fa094c17101c9049e11782bb05f5049612d82fa824704cc0b0814282430d6416d839e823f0b6c39e411d82d20dfc024411b833a036208bc2e50ebd045620d8282821f089c02a4109800e0c0207fc1b906fe0e6a07ec0250531039e1b3872281af09bc3a740cf80d6033a068c367074d033e031801a819b0ebc22d409f8e6a0e6a049c1c50e560e72011c0230459023e0c6844b07490226039808e80fb0d4c1164049837201241cd407b85ca007a02fc06f01d1016e170875e80a70d9c026405188b6109c17d404d888a0e9a025c759027d00ee1c38169007501261f9817a808f02cc0764043804a0ea201ec41b04fd00ee1ff83a880730e1c1d2403582d20fe2014c1b705aa016404e80e4804b10842344023882a116a00fc06f01dd007601580bb01ce0b22001c70f003a1b8c00f86fd00061b243698039004a012c1e0843d00461c541dd840b04f60132011c3350411000e00186c9003e1bf40fb8707040e011a00fc01f0e1d00861fc83e70285007e00f86cf00461c5409d870d00760082011c6c9042a0086010876b0d91008636483c1087a008438a8215004500861dc8205003e1b3c0108033003a1b8c193813b0e1a00ec02187070432112402881e8803f0084019801d0dc61b4c364801f0e2a0cd401483e30e360c743878215023900a6364801f0e2a1b4c0fa8115078210f4011c01d0dc60cd40108033068e024c18d8321063a1b7c38d817d051a043c02080770175007e364801f003a1b8c38780230e0e0cec100840c80470c9c0108033089208940108327006608640f4828b0892000c02b82470485008600e86e30d921b4c01c80030db2008401186f5019a01241dd83b9077e102c1e383f700520bfc19d83350e0e1c54022870f006a1bf419382190862091c124829d059200f4367808900a601f40898129033205d436f403d805e08ec0f340358042082c0ef4029803a1b8c36480230dea1b6401086d30072033402483b907c2054c37880290e2a0eec21281290e3900a600e86e300461bd436486d300721b6401080cd00920ee41f081530de20efc1fb83bb084a00a436f809f0dfa00d4197805b033605ac01e810e80b71b2436986d900461bd400e86e300720084066804907720f8408b81530de20eec21280290dbe027c37e805b0e1a084c0c380ff02ae0f0421e86b5068e0c740e0805d87f211441cc405b865e00d436480210072033402483bf07ee0eec1e683c501061b3c071805300b6017409b822900be07ac0c8807a813f008c37a86c90db200843698039019a01241e0843d041a0c7a02fc03500be09da03dc279013d017e0b5819a807b1b2436c802100461bd43698039019a01241dc83c702921b3c029807a80471b64011871500be1bc400e86e3066a1b2401086d3007200f402583c1087a0d1c19081270dbd017e00e86e30d920084369803908720f941e080cf0091008e36480cf0d9204ac36f80210da600e41c9832502f201241ef80fc803b007438a805f0d92034406b86df0da60074011871481af007408f871480bf049437a40238d92008c01c804907761094096804d8eae1c6a00ec04d0e0e00741b7404d8e1e1b2410183330da600e41d686c90096000401180d700be1b7a020c32f006a07aa00ec24500061b4c364801d0082084c101870d048e1c1a020c6c90072046c36f80230095007600e811b0dbd007600186c90da600e400e87070082084c023c2470e19010600186c90da600e419080230776109407e816b02421bd4096871b00521b6400e8707008e07441a282470492013438780d7008210c410f8033065a0a240f5834106ea08ec043404d860a0c440018249048e)) (q (ReplayFast.packedGroup 6 0x33407182f3090a030427c411386a6038e0e381cb04b2053a001c113033e0a441388363025e071c0e681cb05fa1d2400b842905960d94141813b03e20e340e785090a0612dc0da813706a6036c22b84590006033420d84130526038c14041cf839a07241798043074e0e1c23184dd08a60cba0cfc271025e099416582e305ca067c0d3c27102ed067e0e381cb09fe12bc1a981b3026e116420981790461038e071823082ef07bc2144173836a0b6c1a98023026d040e081841f052d053608f8359029711642098230825f09c40978749094904be0a58483022613a426d80e109ee04bc228872100720304276414b81c209c41b184eb099613dc0a582a505fa044c27682c309d204bc22883670e42004c1d1414b84e20d8c275809905b203840e381cd0502106c22b8113025e13a209ec41f08320a0209ac1cd03920e1c14d413183de0cdc122412f820e1292089c2e304d5042625482510959041e1a981dc807b00f41604103839607340d6410183620c92007c44108861c842298112801b003400740fb801a04d206fc00d04a501960068064819f0034145407f801a08ca036c00d034d00fe00680ce8037003400d4019802e10c4126400d8032003401f810102960b82006c03f003204040a5806d0ed200fc18a8309001a12f41ae820880db006403f84ef007e05340064019807e01fc00c403f807e098c06f403f81f601b418a830f0612040c080836906b600fc137806f02a100fe37286d50e3200fc19c8159079101b607d8315061e0c24081836902ce0d74137806d0dca1b540ac871881f701fc1d540df862a0c3c1b48234809706f408f83590095031e0058009018d02260b3808881bb0a8c0f340d5832609fa05bc161016d02ee0db817280bb04f402e403b836e00ea05bc1bd045d028e0d0872680db126426480f500fe133200cc12f00da0064240409f83de0a7203fc315061e0da400bc2690855004e1c2875c801b04bc0098017001a01b600c847101ea124200bc013033e02da009c013002e01b40cf8131014607d41c782e1039e1bb437486f301aa0d5423a406d80fe00341a5806d08f603dc26b406d80da0c54184810106ba027c23a8355067605da04fc31506120d7407b8197098a059405d86e680db040c07d8101031e027c07b84c508de13840b4834d099a0714099840108060fe422980dd01be1aac35486a700da0df41bd8106813f040c07d810108fa11d4236849102d20b4423c815f0266071404f840108060df41bd83f908a6037406f86a90d4e01b4083c107021107460b4828880ff0c2418b838306a204c41c7834900fe0c541878309062e0a3404081d080ff0c54184835d066a098c03f4335862a0c241ae800d06690d46006839106a201c40e7833586c203dc23a835506690d860e784c504360cd21a8c309062e0e0c17480ee869b13140af84cc869706bc0d884ba868f0bc41d3434182660cf61b38110867712040b2847482ef1bbc36e81770dcd0cd60b286f285c30b8425c816509910b860b0816309790a861ea802884df0d541a984c082ff09c41b140bb86aa131205ac19104fd006600c80f701e6128a00cc4b101e213ba006c11704de02ec0068019016a0b8415084a3032e12640b1813900b605fa150c33501e2132404b8315061e0c241b3875f06d20b8c150433589ea03c425a42e189a203c424e42a186b6139c1a986d684df02ec18a830f001a006423d8481035e125408b80b508e211e41b4816306ce0a841b1825504de1c8c24342a188f60c2418b8383091602741bf86da83030b94132414d862a0c2403b835b029902ee0d180d90ebe003400c82e105ca02ea097c1a3025d05fe07884aa811f0a841c2808e816f003400c8101030205fc1c080b6831b05a40c64045808a1dba007c00f001208ca18cc2d703590c36131876c8617057c0e2429d885e1d7209ac34b067e04d2021c2f300860a6a130c2610e91079e13982ef052d07460e881e681470744051428b83a20a72119c1d10465069e0e881a6819f0744067413583a20c6200dc1d10035045613982d7022901b609a835105160fe2032c1d100ca01b2129c1d100d210b20e9c30b0d161a3c152856483a30c340e881d304a50cce12e832b01a10cc617880d0829701bc0a543138e6e047a186c313061a0da2197c1b5026d027e0da809e827306e409c432d85e20e92195c73b05f5053e16f802303b9042e0b3810b029d0ca60de835505a20e72141c34b05060d6a193c387000501fe038807e858f118c22981dc851f0b1c162828e84ff05a413f426584ca0bf2192c16503890c8e0c881c4864304cc1ff80d0822b03fc1bf811484330b4410c40cd836a033218fc31f0cf20ab42ae431f85620aac2b0431d815604340bf41f3808a07ca18dc40303890536080814c86230b3c166868086170c2c2b082a90d110c2e15682a30ac5060e16982cf059a172a017c0af005e03a2051c18303020404051412f820204ba0f3c1e7001a0c62036c06d0035073e18481ce825f040c09742038e021c2410186c083c70cac0f143058c4a075c31341f580e207d217fc2ef05290056007801485db0ba400f42eb81a21cdc09b429982d20a62164c075014b0294074404981d20dfc04a8048857b101c01c42bb836a064409cc73501fd00ee099803a80bb06dc09c817702da017215bc6170322) (q (ReplayFast.packedGroup 6 0x21c133831f0756032c17882fb08661c841d38365048e046436886e10df602c40ac83048197032c331405381f6031406180f30b8616ec2c982f106a60d9c04082eb00a605740dc85810b42040e01f873281f7159c178853b0abe03ec030854903720baa07dc55f0a76159c178851901db06fc17540eb84ce015602a838b013d01860c3806900c103760dd80db02d20a82065c68d0022193a05dc16106e501d603a80ee81731d4c07d405583de08dc033842f00a9019e0f7876e80ab07041b4401b8036019c02a40b386a60aca058c6cd0da21b8436382070e2502be0d4831880eb0b1402a406780ce01d2008c19303a100260088009017102a62bc82ad0d4501d603a801a814f0d9c099811108a1001e3ac84088007001c0018300800f000c00340a58e16078c37b408f88a60acc39f82b901750206178815280fb1cb4395810080e301640bd4043836a058c391404181be0292009c38104ed000e009800301e603d40e681cb090613dc178819b083e0304276813509b5008e13182348007000c011849309e203c4009402380260b7c00180410026143c06d81cd03960ebc23480228083000c28782f30182142a011c0d1099d004e0018013096601c40748003002612cc03880410a0e008c04a80ef058a010c26c80a7015e124c15281cf0a1501c6001801309e2004c00180410a0e12cc16b807101ba1402021c2d700f90106001801309660ba402084f101d6020428080cb01b9010600980030082142c0018013016212ca020c003002612cc05984d90152124c287800300260102017c25f042d004e00984b7002607340e4802f095e067c24d8367008500be0608013096e004c239801305e2008c15684ad055212bc13a82b1094e07340e581ef04ce1d741c284a1005e118c23283f5031a127c1c08109059e06b40d58103032a023a066c1e104da0a3c11f40138046004c06681f50a05033617c82f7019901f60e381cd06fe03fc3a082848027008c00980ed03ea01f41518113025e0d0c27e4113868613aa03ec2a905e20b4424482f900f903b607681f509fd03b617c82f1019b0b4403ec353038e07340e5822d082611640f6839c807b099c04340138182008c0098019055a0612017c3a5074e0e141b2813080330ba405880ec802707d4244803d002611dc1ac80188027008c01e81f509120bc416881c70396007c17682c3091a0aac242802f0e42004c1d2403d83ea096c244402f882201f2011c02f019a053c01e81730226008c060813d00be11da09ec0230102030424482d105e207340e481cb023e05f42288257079612140f786ae80470bc401180330186031403680df021d008e04a8023027a02c617480b102eb01840774023838e1ab4011413d81821232089c17302ea044c07b84d303ea13a409e818781de03a416280af039d04f6168805700de04f425f417582ea061607b84ea82eb0b441788003039a072c07b804709a60bb40dc84db099612fc0b4813307fa0eac359417382e613540898505068605d20b9c17309fe0b4427680f7091e05541028057027a130a0b9c17302eb123c07b84ec82e7090426a81130686141201ec0cd005e000c2858185092613c400181730a02032c01e80e901bb000c02b806f02ea037201ec003014e02a401e4185800613c40018185099e061c26382ed00de007c28382c50226136412581cf80aa01b20c3c1b50006057c0e2840308a6047c0fa8500830b000c0ca84e2804707340e582d7088e071c0e6802282eb0d64263406180c201b20b9c003030e090401e412f84b604ba0a7c02f0a1a13dc001850f018203dc24b414b823e057c39a40cd894a00bc2578003096603dc0608472805f00bc25b80cd094103760e381cb02960aca066c2f3039a07240b9403d82ea141a017c02f068600f2065c00305a2033201ec02f01960b2c15a82b905a21ca401e40cb829e02540e381cd01960a0420b841d014e000c06e81758226136206ec1c901b9032e001850709be14241c380ca829f03a40a6c06900c201fa09ec1c70396053201ec0030a0e00f426c411385ae053a01ec1c7039a072c16b837f007900be001802f09260b4424b80030926044c1c280ca8227000c24981c9039a044c17f841f05de072c35881ac8227125c1c3847e81970bbc0e681c902260bfa017c02f0196073c0e481cd05de0a5c20f845301ee13ac17684bf023e07d427440cb805e000c25985070196143a066c2db0a01032e001804709b2010606a84e2805f000c0ba80cb0966033400181f505ae00bc0a784d8805f09e402081c7039a00bc3a2813d082e0a0404a8184827b0bcc0e681c9083a0a5a066c175027a0bcc16b80cc827b071c35640cb82ea079c35282cd038e07340e480cb027a03720f3c2cd05e603320e7c0f7094905d6001850f01ee13da0b9c387052a044e1d8817480470b5c1404003822e000a00cc1c703960b6c011811e8007035c00c8003094a139408984e88207036c25240cd839a07240814019819a000c006c2690ebe0b1400680c1003103360b98117019a09a4078874f0951067e2578387094105ce06680d70911053e0e381cd01fe0dfc3a1412f838e072c0b940e382220f9a066c0cd0006071c0e5835305b606d409b8459082608b4118825900ae129c17280ee819b000c066811309f5033607882dd01b6000c0e681cb06a6) (ReplayFast.packedGroup 6 0x2542888061008e14c429780250a4d025607c810f008e03dc1b380310266057c0d8834708c61194233846b08a60ec41f883b7023e056c0e285550ade02542b6410f806203d407b851d023e11443908119065903e6099815f036203d407b81f504c608d41b285170222114419440e3829a0552059c2630eb6019411a803d086102560c481f6804b0e1c01c802503ed023e17782a30215008612d80510165001616f81b700b2001408f845108b60fe41da8128800b0d6402c8145023d00060b380050c9a17f400081b902ba1a4c0fa85c10c561984053872c800b0004002802100e601dc2d380f10a9a098c07c803d01820112010c0050bd200040fa8617036a169c396845101e215340718656800b059c000815d000a06442f881f5032206bc15b802101b616d2002c1f5035e023c2c580050be1023e0d78095038a023c201409580fa1672010c13306aa0082047c3550266023a010c09502da01740104095825605bc13e813e8003000404a8167021e053a04ac3ab000205740b3814b04361adc0a981970bfa1a143158151036e047c099809482a7086c0a986090d0a06d431a81c50266055e047840282a7086c0dc82db073a114422e83b7038a17f43158693068219820a8c5fd02a21a120a0c6c3040607fc35d410f8282043c32641518c5604cc025414f8bd2194c30b80cb0c99052e0b3835e81d303a4012827a828306540cb864281d30bcc0744131837605c2010c1610041043e0c98660800b184c0c882bd000a03c429940b984c602e207cc263061a02e611a80b90eb5038e39081650682038a000c027000204f410d835f0c6a1a841d583670e3204ec33780c10d3a08e41934071836a0644047831a80df015c01e4001804e01bc0008071021e0bac3154071837206fc0de864d0b8208142fe4001804e04f4000401b817e006a000c06f0756009c1af821b0d9600040da82db0166114439080e300720504002807102950016060860e8003086c1af80e101f20f641ee83c7077a000412c81b505b602cc22e83b70262070c07380050da9043e17980c10d1d00fe05e80bf00fe00fc08740e38c4208f40a7407182c60d9c09980e300e1053e06086728297030431d407186ae01c20a0c0c10bb104f60b380b7817a02fc057c03f010901be3498027016e0d4c0da82db0c7e058c0498675017a02fc0c880af0cad013e037804e826b0b6c04940b7804e0d7c10d83ab0c261adc31f81b5026e11641f584510266032c09180b707f2015c02c816d0bba055432b413182020714097c1630bc904b6133808c808b01143b884310edd027e1ac809f023d0416124811e813f083422c409582ae1142033c1bf05e60baa013c02700ce09a40b3808c804f019c013855f0a5214ec0de81030ace0bac07382f304aa09642b181770ab9009e0da80950a5a14fc0b28355026615cc1b3855502220f9c200845102f602dc07d872d0732009c07c812d084a0f6a04ac067036a04dc2288721012a14d42928367047a040c1348723074614c412c8385013e14aa04ac1b5026e11741db845b076a11641f5845106a60b6c0b281170202063c09785130a7201640728191028202540828536825f0594099817b00b2145c19e85228207058c0b0852880cf15942a281030ae215ec1b380670a4206cc175804305e6095412c857700aa15a2033c367003e06d4175804305e6095412c857700ce15a2081c5650a6606c40b285710a8a04cc081857b06ce04442ac410388a2040a093c539070e150a08cc517070e147a081c32f0ac902460dc80910c4a04cc2fb40fd85a20aca06ac00301aa03dc34340d585e2000c01880f701e61a0c2dd865b007203541c384650c8e0ec4023823b0d0100de01b803881d30e1c11d40af82ce040a027c16701090126189832c800703dc0014037870e03f2001c031023201240a386910552096c001817d0bfd000e0a386910cc60b3c12d82fb086a114c20c8433083a13cc03782ed015e03a434682bf0442088c1a98137072e025421f81f7050206941bc80370712013c00140af88a60bb4346813704e602ba024c119059e00c4178825b00920aa417d84330e420cc401c8618809318a412d82f1059e0bd4198836708ce11a41d9842700920bec2fd82ed03a5046608c80f30b85046608c82a905de0b3c079825b05f610cc39080390b55046601880f30b7d044e0d881b30b09042e12d817c81db096c07683ed024503b61678427082a049a066c2f101d902ee1b38161010102c61b380b080d30bc419583a0806300c405d806904aa03dc07a851d00c2155400c854b018603142b682bb01be0574045404185ce0332005c00b008102ee11480ba817304ec05c4069806201a405d825d0ced02ee12d803080d300c412a80bb01e6096c2dd806701de01a40ba40dd8aba03cc2dc40bb84b6157a036c34f0215000e0ed81d90005014e0ca80ca809b04cc06e404986ae02ea018c05301ee044c018853f0a720b3c03080190186031429b854101be06440b480488063044c02980f700c2006406180c501be043c074806d006202140ae811905e206d402682eb069e0d540a8852c8233156c2a782bb0ae9044e02980f701ea1474289852302130bc40da82ea81f706c418540cb836a052a058c1bd02c21c8a029c0fb05ea030c062805300c2006406f82d1021e03bc074806d0066)))) (q (q (ReplayFast.packedGroup 6 0xbbc0104025817601440028003017e00c406380250ea2017a05dc003000a0144176802580d20bbc096808d04aa0092024c09d009214fa02cc09d00b214ea028c005013a02cc12d80508167147407a855e80db02740368566815314d42988529016a149a044c51301ea14ea024c031013a1494093804880d300c404e85430ac614c403480df0aad009604e80890ae615ac01285348113027405d80a905f60a9c29e852b0aba154c0de804c80a304b400280b30062027406780f501ba01440a380cd05f610cc3908088819f00140598031013a148c28f851b0a320bc415382fb08661c840674005800a059c05b8004807f00fc0358086804b0bbc012405180620142075c2f3006d035616b811c819306bc1914069806201a2059c09d016502ee1688026813b032406a4091813a03aa012c257054e05f2010c2cf0041001e1a985f6800b02440038005012a009406083430cda17bc05d85b28123001c002802501820d0c07a85b2800f024400181b905de001404a800701da196c05d82eb0bbd02ee00180db01761862076c0f50121001e2f98671000e188a048c00303720bbc0028095004a0d0c2db859105d616ba002c025018202540488003068603b407c82f10372001430382eb0bc5001617880db000606e40b480f501fa0014099862881fb0c8431940f981b6184434f80bb0c7903b62c485cd0b36037c2df4091800603e401c846308a603b40b48287000600941a1809508a603f406d809081fb0a1c194858481f3000c0768095004a0d0c2e180db0bfe1a1c05d862c81db02540128343000603b401c846308d603d422983b7050e03e42c240ed832203d42c685d10196167a014c1af0051037e0c880ca804b002c01240bb82660012012c025017603d406f80c10d11037e05d80f5004a1a3406d80bf0c92189c32e80df048502ee01285d70182174c2de80bf0b4a161c0db85990b6201360af802983220af2012c095030602ec07a80250006030434185fb0c52013432f402581b60bbc151827301da000c04e80250cb617ac01483cf07a60f441e5841b086a066417d40ed817e1a1c2ff81210c9d02ee04a818301da03042ed85cd0b1202ec2cd40ed80060bbc15180fd01da100421982fb004a15fc12d80f881fb0a8c17785d10b1a16dc2e1859f032203ec2028427024903e60db85970b7616bc0af832281db1c8419880390b2103ae151811481bf17e414c865c8027058c00940cf81ea033c1968522819f03d407b81190a45033615882a70ac502fe0b58002815310cc21a872108a600e405f406f80de02a205fc555023e149a017c225005d02ce16982cf0a39023e0fe8704811302242b34075860e0c0c1c640598abe023c2b3400780b204cc0b08007065101a606a856e80a303542b1402d85de042a009c1650af9000e02880130006185406080e30b26186431482d30c5a01a4177802d065600e2034c0c10c52068415187270c4d00b612d80950c49000e0288013000607d42c980f30a75000e29d80030c49004e00980510c9e0cc41788469084e00b403485e70036168416980750c8e096c060803f05f6192c03582a7007a191203ac095005901a605d80950c8d00b600980510c9e0cc423184530a92035419485e700ee03cc2d0401380a2004c07181a1018200b42e18691016602542ff80a30d0e06ec02c83570d1a0a8c076402d8182051c0d080e305ea028c0598095017a01a412a8087005a01e4113824f027607541154069862201a41988469084e0bec1518681017617e2034c683017617ea009c05100ea004c28c80690acd023e2948103011d01a602381f50622157c17a806103a6158c2a8836704b60e1c034401385a203540fa85c305e20cc4231846908a6109c194858100e6004c2df82a905f60954043401383ea170c17880bf05f60ab415885bd002616e205fc25d01d616e203ac05100ea03542b380cd0abd022601c855080eb0144079856705e2098c11a8365074e118c229872d011214a2037c2a9054615d2028c05100de02fc07a8074817f01bc02880f70a6d02861b2802280eb002c2c7406f80de014407c80f500ea042400585a880eb168c005c0bd017e037c0058075019d006e02f801f05920284162801a81f30254037c05100de03542a781090a95023e178836706ae0522037c0f500a207d407b851480a3014404780f900de038c05180f50b3616442cc80250b3d01be07c80f501aa144c29f85430a8e011c16782ef00de096c17d84330e42049c19640f9818200c2047c09503ea014407a80f70a2501be03782a9055a18da037c5410546150a036c0d501ea148a028c06f011e03d407b806d0a460b440da8061008e07d42bc85750ae6096c17782a300a204da036c0f501ee01bc17881b500da013c175851c80db01cc198846308a601b407e40b3863a00fa047c03f015604340ce408b80e6098c0b3808a80df03d404780e3036a02cc2c6815f0266030405185db0bae0bbc15180950ba2047c1ac817d08b2095c1f585c900de050a059c08f01c603d405980c1014616242c380250afd02ce04781b501660bc407180f5018203e408880a3021d0446198846308ca114c1d8811f03ee0e1c2d7410f8b9604142d840f985d61732059c08f012b030405e80bf0165023e07a80f7012a14d42918061008e07d42bc8575011e15ca04ac0f501ee) (q (ReplayFast.packedGroup 6 0x4cc03880a880170304000c001001500a61aa80f1009a01740cb801d8266055c07d40018002009400d83ab012a07d405c86f306aa00a4009400b804a006c085835f0016000435c80d30dd5002e013800b00390096012808b009e08640b3813d004e014c06480b500de041c0dc809708b60ed407280570109009601281670186031405740258116013c02f805b00c601ac03f8027004a03c4022805480bf01240648041019a019c037405b82ce1cca02ac219036a024c1a980f100bd014e07881b50432013402f805d02c60d4c0cb8092808b065407b402380460b1c009403b806e07ec3624037805e00c410781f90d7d00c61098211011d00be0a08203042a0804381402d83ea009a00dc01b0102058c07f4029810203c4081402582c6013407880fc803705840b28048801b0024006813d012a002c06083ab02160d7c00e8711023602ac05681e50d96082c37f4009803600a40128037001200bc00d802106ce058c0da802d038a100439083a700620ad40e2840308a60cbc04983550e9e1802016c037001206d4017801b00420d9c0b18195032e19042f68355001e0dcc12a83630cca0b5c1ce802d08a20184390823d0ccd00de004801b00f600b400d807b001200840b18037036a07142018453065e035c2e2403781e20022018c269003500be00d8009005e01ec2e4802901e215aa017c0310b921814335800900520b7c017403183ea181433580090d2e00a416d802f803e15aa004c01b00121574010867f06ce00bc06180c500620b8c05c8065061900c600d8269001215741b18679022e16e404c867705aa00dc0df845b076a05e4072402f84d2196433d80e906c619e2004c01b0cb2008433f8367018219ec13d846307d2002c00480950b7217d40988676805b065407885ac8053030400d82690089006e00d802c803f0d540de816500a9006e079803b00d202fc0b1801b005204cc1aa8071005e038c0fa809d00a600c200dc03b00d202fc0da816301e6007c03b801b059600c404e835300ab0654049403b837e03cc05f816300aa00a43968451068200ea02ac0bf027a03c404e40378cee041c2dc4021804200dc02d8626806f00840398269022e0d8c2cc80f10a81008603980250136008401b811704d2035c02a80f104f2165c2ca8353055e075c12c80a4806f01cc2a180370b3601ec2f180d50202100c0fa8453065e18ca06ac1950c3d00de03980f10a8500860398021004b035c01340218136008407881170b3d008604d82a5052201cc063826904e609e407580f10b220b94130807b04ca18740f28021006e075c012409b81361864039853b0c5a03540c5862881ab035c31282d700e614ec0308593037e0264083845b076a039402b8269010d026e039853b0c2a026c30c819301a901ce13480c100560116022875e806f18bc30d82f304e600da015c269010e09943b8875308be1ce4015874c8043177c2f1818b0bc1004e2c081b50026118c229832f0b0a035c03940138b1a01cc2be801306ce08f42c480d70b0a010c010825500aa160a086c1bd073a1cb416b805880070d542c2400180060002013c003004d042e001821a8213000c3394103800614ca07fc0030bc903f6001854481f3000c31040f7800616d207ac0030c8503ce001866881db000c33040e7800619d206fc0030d350376001868a81a3000c31c40cf80061762066c0030d1d032e00185648193000c34240bf800619f205ec0030bd102ee001854c816f000c32a40b580061932059c0030aed02a600185588143000c2bd409f8006148204ec0030ad1024600185f08113000c3044081800617f2039c0030b1501be00185c080db000c2ee40698006171a02fc0030b9d017600185a680b3000c2ea4051800618d2026c0030b39012e001863a8093000c315404180061a4a01fc0030c7d00ee00186988063000c34a402f80061942016c0030c6100a60018602804b09641ab835f0df1008612c8722803b000c00e86610b82193406d8001000618ac3478693007602dc2fe401d803a0eac01040238006183c2f2823d0c25008600180010042025405b835306be1bcc0b2812e8043000c0da8001012a02dc34e86a10ca6182431a804d0cdd007613480870ebe02f41b182c3058a007422f400984d200fa003c0030bd204e4306400586aa001a001c0090042000c200872101420d1a001c00301ea009407b80050a2602fc28a851702c60322010c009000a000c07b80f503ea148a001c005005203cc00180210a7600b4004833108c6114c07f8022805b001401480f30acd00a60128593004a001405f85a10372170c17880090a320b44068846308a60ca407f839b0b0216f41bb80730082037415883328047158c0ef85608043000c00481f50012008c131875b067e0a440028021017207cc04880f5005e1582012c1f50011008628c8523016a145a004c00300a20094014815d000a00c404e8009004201b42b74021800a01640d78031013a008401682f901ce01ba016c005013a00c4034802d015100862a0854305460082004c005017e00c402f8009087d00a60018051004a0014176805902ba027417a8069009201b401483ab029604cc1ac80cb013e1adc02e804a805314d429480290a4d01b62b9855f00521552024c09d0092151a028c02502ba001404e8089016601b41b380808043) (ReplayFast.packedGroup 4 0x240178037006200ec35e400786aa029c1ce4001804a001c0408001001601bc0fa80610192033407681050081002e0038025010206f4024801b0e5a1144020834101d9001e003800b0022006439680f108a21c8400e80b3047a028200ec01906aa002c0da80110e5a11641f5812300ae00f40064019802203840038025004603c4085809502050046012801b0002002c00c8355000e06d400880cf01ee01b415e8341032a114404f80a30219004600081f5008e004416b82db01bd004600080e30022009400d800b00320d5400381b5073a007c22881090e4208f40734019836a004c04880e303ea00440858089032a04d2008c02d013d002e000802501fe002c02680e303ea03f402882db003e03e2005c0070096009407f872d08a21c8407c8039007d001e00580070002018407880f7003e0b5c10c81df00b1002e0038001018201840da80250036027c07e872d08a202a41a080a0800f030401281030002009403080f100250006012801b0002002c0088103010202f40cb80f1000e00640094011837a0d5400e8049016a04cc008806f01b60774228803501d9004600e80b5008a000407680110032037200ec04506aa0004012801b0052007407a801f05ae006405b401d832e007409c801901a101161aa800b004a006c06580fd0176))) (q (ReplayFast.packedGroup 3 0x35c2d585bb016200241a481a7001616fc0c58518803709a4000400582ce0012003c167000e182c343800f0ba20004078807d004e063c006817f0035003e000801f0e91001e1b38007001e007200fc00105ca020c077400f800205740da800f06e609543a4401d8002001c172836702ce05742fb81bd001e0dcc12a82fc800f059c0ae801d0bee16ec0dd82df000e196a00ec3670002059c0ae8113001e0dc41b9834504aa002c013836301e2004c2e582d7000e16ba005c001001a05fc0d1800a80370d2400540198012010a008c0210001002e13880d90016087c01981e903d60e5414f807480130964004400b843a) (q (ReplayFast.packedGroup 2 0x400181810015000e00d80010012035c0138011000a059c3a4801706ca006400380f100050026006802b000100160008269001e004c008800102ba035c00582fd037e00143b8800706ca0024391400b8002035c0d38087002a0d24005401582ce031c00a80788027000400d83630b7a059c00980110b86) (ReplayFast.packedGroup 0 0xd808d0036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12984 : (runProg 5 (evenMask 217) (s12984,get4 s12984 0) p12984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s12984 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1827,Z3614,Z5464⟩,⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z2158,(R Z4078 u96 96),(R Z5718 u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2505 49),Z4603,(R Z7769 u108 108)⟩,⟨(R (R Z1355 u89 89) u94 94),(R u124 Z2988 124),(R Z5091 u96 96),(R (R Z1355 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z37 1),(R u45 Z1879 45),Z3719,(R (R Z5527 u87 87) u91 91)⟩,⟨Z486,(R (R Z2236 u108 108) u111 111),(R Z4143 u91 91),(R Z5810 u127 127)⟩,⟨(R u84 Z1020 84),(R u49 Z2526 49),Z4916,(R u84 Z1020 84)⟩,⟨(R u124 Z1455 124),(R (R Z3232 u61 61) u64 64),(R Z5116 u96 96),(R u124 Z1455 124)⟩⟩,⟨⟨(R u1 Z101 1),Z1973,Z3826,(R Z5588 u91 91)⟩,⟨(R u79 (R u75 Z545 75) 79),(R (R u45 Z2312 45) u61 61),Z4334,(R (R Z6856 u68 68) u108 108)⟩,⟨Z1118,(R u113 Z2614 113),(R Z4972 u87 87),Z1118⟩,⟨(R u16 Z1618 16),Z3357,(R Z5143 u96 96),(R u16 Z1618 16)⟩⟩,⟨⟨(R u72 Z275 72),(R u103 Z2058 103),Z3881,(R (R Z5658 u91 91) u96 96)⟩,⟨Z671,(R u109 Z2356 109),(R Z4494 u91 91),(R (R Z7617 u64 64) u108 108)⟩,⟨(R u56 Z1205 56),(R Z2785 u126 126),(R Z5005 u96 96),(R u56 Z1205 56)⟩,⟨Z1749,Z3498,(R Z5424 u87 87),Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1832,Z3620,Z5476⟩,⟨(R u72 (R (R Z402 u68 68) u71 71) 72),Z2171,Z4087,(R Z5732 u96 96)⟩,⟨(R Z907 u20 20),(R u113 Z2510 113),(R Z4671 u127 127),(R Z7797 u108 108)⟩,⟨Z1369,Z3019,Z5096,Z1369⟩⟩,⟨⟨(R u1 Z43 1),Z1924,Z3735,(R (R Z5536 u87 87) u96 96)⟩,⟨Z498,Z2249,Z4155,Z6401⟩,⟨(R u84 Z1028 84),(R u113 Z2552 113),(R Z4955 u96 96),(R u84 Z1028 84)⟩,⟨(R u29 Z1471 29),(R (R Z3237 u31 31) u61 61),(R Z5126 u127 127),(R u29 Z1471 29)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R u103 Z2015 103),Z3854,(R Z5601 u96 96)⟩,⟨Z565,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z4378 u87 87) u96 96),(R Z6876 u68 68)⟩,⟨Z1133,(R u124 (R u84 Z2674 84) 124),(R Z4980 u96 96),Z1133⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3385,(R Z5156 u127 127),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u72 Z284 72),(R u103 (R u72 Z2065 72) 103),Z3885,(R Z5667 u91 91)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R u109 Z2362 109),(R Z4519 u96 96),(R Z7642 u64 64)⟩,⟨(R u29 Z1255 29),(R (R (R Z2835 u87 87) u120 120) u127 127),Z5016,(R u29 Z1255 29)⟩,⟨Z1762,Z3528,Z5438,Z1762⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1836,Z3671,(R Z5498 u127 127)⟩,⟨(R Z429 u11 11),Z2189,Z4102,(R (R Z5742 u96 96) u127 127)⟩,⟨Z953,(R u113 Z2515 113),Z4906,(R (R Z7826 u64 64) u108 108)⟩,⟨Z1414,(R u124 Z3091 124),(R (R Z5103 u87 87) u91 91),Z1414⟩⟩,⟨⟨(R u65 Z69 65),Z1949,Z3756,(R Z5546 u87 87)⟩,⟨Z503,Z2260,Z4170,(R Z6645 u108 108)⟩,⟨(R u84 Z1037 84),(R u49 Z2576 49),Z4960,(R u84 Z1037 84)⟩,⟨(R u29 Z1502 29),Z3333,(R Z5131 u91 91),(R u29 Z1502 29)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R u103 (R Z2028 u71 71) 103) u111 111),Z3873,Z5612⟩,⟨(R u16 Z582 16),(R u62 (R u45 Z2332 45) 62),(R Z4426 u96 96),(R (R (R Z7157 u64 64) u71 71) u108 108)⟩,⟨(R (R Z1146 u85 85) u94 94),(R u62 Z2743 62),(R (R Z4991 u91 91) u96 96),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3452,(R Z5164 u127 127),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u72 Z288 72),(R u72 Z2074 72),Z4050,(R (R Z5679 u91 91) u127 127)⟩,⟨(R u16 Z789 16),(R u45 Z2385 45),(R Z4535 u96 96),Z7680⟩,⟨Z1315,(R (R u56 Z2862 56) u64 64),Z5024,Z1315⟩,⟨(R u103 Z1797 103),Z3540,(R Z5449 u91 91),(R u103 Z1797 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1847,Z3708,(R (R (R Z5521 u87 87) u91 91) u96 96)⟩,⟨Z472,(R Z2212 u11 11),(R Z4134 u87 87),(R Z5782 u127 127)⟩,⟨(R (R Z988 u87 87) u91 91),(R u113 Z2521 113),(R Z4910 u96 96),(R Z7845 u64 64)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5108 u87 87),(R (R Z1437 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z89 1),Z1963,Z3763,(R Z5567 u87 87)⟩,⟨Z509,(R u45 Z2301 45),(R Z4314 u87 87),(R Z6824 u68 68)⟩,⟨Z1101,(R u49 Z2588 49),(R (R Z4967 u87 87) u91 91),Z1101⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3351,(R Z5138 u96 96),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨Z267,(R u56 Z2042 56),Z3877,(R (R Z5653 u91 91) u96 96)⟩,⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R u45 Z2336 45),Z4451,Z7285⟩,⟨Z1167,(R u62 Z2754 62),(R Z4997 u91 91),Z1167⟩,⟨Z1729,Z3469,Z5178,Z1729⟩⟩,⟨⟨Z298,Z2136,(R Z4066 u87 87),(R Z5710 u96 96)⟩,⟨(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 Z2453 16),Z4567,Z7743⟩,⟨Z1327,(R u62 Z2952 62),(R Z5046 u127 127),Z1327⟩,⟨Z1823,Z3589,(R Z5457 u96 96),Z1823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1828,Z3615,Z5468⟩,⟨(R u72 Z395 72),Z2159,(R Z4079 u96 96),(R Z5719 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2506 113),(R Z4619 u127 127),Z7770⟩,⟨(R (R Z1356 u89 89) u94 94),(R Z2997 u126 126),Z5092,(R (R Z1356 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z38 1),(R u45 Z1880 45),Z3722,(R (R (R Z5531 u87 87) u91 91) u127 127)⟩,⟨Z491,Z2243,(R Z4146 u96 96),(R Z5842 u127 127)⟩,⟨(R u84 Z1022 84),(R u49 Z2530 49),(R Z4920 u127 127),(R u84 Z1022 84)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R (R Z3233 u31 31) u61 61) u64 64),Z5118,(R u124 (R u84 Z1459 84) 124)⟩⟩,⟨⟨(R u1 Z104 1),Z1974,Z3827,(R Z5593 u91 91)⟩,⟨(R u79 (R u75 Z551 75) 79),(R u109 Z2314 109),Z4347,(R Z6857 u68 68)⟩,⟨Z1119,(R u113 Z2617 113),(R Z4973 u87 87),Z1119⟩,⟨(R u16 Z1623 16),Z3372,(R (R Z5147 u96 96) u127 127),(R u16 Z1623 16)⟩⟩,⟨⟨(R u72 Z276 72),(R u103 (R u72 Z2060 72) 103),Z3882,(R (R (R Z5662 u91 91) u96 96) u127 127)⟩,⟨(R u16 Z682 16),(R u109 Z2357 109),(R Z4495 u91 91),Z7625⟩,⟨(R u56 Z1210 56),(R (R Z2786 u120 120) u126 126),(R Z5006 u96 96),(R u56 Z1210 56)⟩,⟨Z1759,Z3501,(R Z5425 u87 87),Z1759⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1833,Z3633,(R Z5480 u127 127)⟩,⟨(R (R u72 (R Z403 u71 71) 72) u80 80),Z2180,Z4094,(R Z5733 u96 96)⟩,⟨(R u84 Z920 84),(R u113 Z2512 113),Z4675,(R Z7798 u108 108)⟩,⟨Z1375,(R u124 Z3033 124),Z5097,Z1375⟩⟩,⟨⟨(R u65 Z66 65),Z1925,Z3737,(R (R Z5537 u87 87) u96 96)⟩,⟨Z499,Z2253,Z4162,Z6481⟩,⟨(R u84 Z1030 84),(R u113 Z2554 113),Z4956,(R u84 Z1030 84)⟩,⟨(R u29 Z1478 29),(R (R (R (R Z3314 u96 96) u120 120) u126 126) u127 127),(R (R Z5127 u91 91) u96 96),(R u29 Z1478 29)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R u103 Z2024 103) u111 111),Z3861,(R Z5602 u96 96)⟩,⟨(R u16 Z576 16),Z2329,(R (R Z4379 u87 87) u96 96),(R (R Z6877 u64 64) u68 68)⟩,⟨(R (R Z1142 u85 85) u94 94),(R u113 Z2708 113),Z4982,(R (R Z1142 u85 85) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3403,Z5158,(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u72 Z285 72),Z2067,Z3886,(R (R Z5671 u91 91) u127 127)⟩,⟨(R (R Z719 u77 77) u80 80),(R u109 Z2364 109),(R Z4527 u96 96),(R Z7668 u108 108)⟩,⟨Z1307,(R u56 Z2846 56),(R Z5020 u127 127),Z1307⟩,⟨Z1763,Z3531,(R (R Z5443 u91 91) u96 96),Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1837,Z3675,(R Z5502 u127 127)⟩,⟨(R u75 (R u65 Z434 65) 75),Z2195,Z4103,(R (R Z5746 u96 96) u127 127)⟩,⟨Z954,(R u113 Z2516 113),(R Z4907 u87 87),(R (R Z7829 u64 64) u108 108)⟩,⟨Z1416,(R u124 Z3093 124),(R (R Z5104 u87 87) u96 96),Z1416⟩⟩,⟨⟨(R u65 Z70 65),Z1951,Z3758,(R Z5553 u87 87)⟩,⟨Z504,(R Z2267 u60 60),Z4171,(R (R Z6649 u64 64) u108 108)⟩,⟨(R u29 Z1044 29),(R u49 Z2578 49),Z4961,(R u29 Z1044 29)⟩,⟨(R u29 Z1503 29),Z3335,(R Z5132 u91 91),(R u29 Z1503 29)⟩⟩,⟨⟨(R u1 Z195 1),(R (R u103 (R Z2029 u71 71) 103) u111 111),Z3874,Z5620⟩,⟨(R u16 Z583 16),(R u45 Z2333 45),(R Z4427 u96 96),(R Z7165 u71 71)⟩,⟨Z1154,(R u62 (R u56 Z2748 56) 62),(R Z4992 u91 91),Z1154⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3454,Z5172,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u72 Z289 72),(R u45 Z2084 45),Z4051,(R Z5693 u91 91)⟩,⟨(R u16 Z790 16),(R u45 Z2394 45),(R (R Z4549 u96 96) u127 127),(R Z7681 u64 64)⟩,⟨Z1316,(R (R u56 Z2864 56) u64 64),(R Z5028 u127 127),Z1316⟩,⟨Z1815,Z3566,(R (R Z5453 u91 91) u127 127),Z1815⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1856,Z3710,(R (R Z5522 u87 87) u91 91)⟩,⟨Z475,(R Z2215 u11 11),(R Z4135 u87 87),Z5797⟩,⟨(R u84 Z1016 84),Z2522,Z4911,Z7846⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z5109 u87 87),(R (R Z1439 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z91 1),Z1968,Z3773,(R Z5572 u87 87)⟩,⟨Z510,(R u45 Z2303 45),Z4318,(R Z6848 u68 68)⟩,⟨Z1107,(R u49 Z2591 49),(R (R Z4968 u87 87) u96 96),Z1107⟩,⟨(R u29 Z1508 29),Z3352,(R Z5139 u96 96),(R u29 Z1508 29)⟩⟩,⟨⟨(R Z268 u8 8),(R u56 Z2044 56),Z3878,(R (R Z5654 u91 91) u96 96)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u62 (R u45 Z2337 45) 62),(R (R Z4471 u91 91) u96 96),Z7287⟩,⟨(R Z1170 u31 31),(R (R Z2781 u120 120) u126 126),(R (R Z5001 u91 91) u127 127),(R Z1170 u31 31)⟩,⟨Z1730,Z3470,(R Z5182 u127 127),Z1730⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z2150,Z4070,(R Z5711 u96 96)⟩,⟨Z830,(R Z2456 u64 64),(R Z4587 u127 127),(R (R Z7753 u64 64) u108 108)⟩,⟨Z1330,(R u62 Z2953 62),(R Z5050 u127 127),Z1330⟩,⟨Z1824,Z3591,(R Z5458 u96 96),Z1824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1830,Z3618,(R Z5472 u127 127)⟩,⟨(R (R u72 (R (R Z400 u68 68) u71 71) 72) u80 80),Z2161,Z4083,(R Z5720 u96 96)⟩,⟨Z883,(R u113 Z2507 113),Z4651,(R Z7776 u108 108)⟩,⟨(R (R Z1358 u89 89) u94 94),Z2999,Z5093,(R (R Z1358 u89 89) u94 94)⟩⟩,⟨⟨(R u1 Z39 1),(R u109 (R u103 Z1899 103) 109),Z3729,(R (R Z5533 u87 87) u96 96)⟩,⟨Z496,Z2246,(R Z4147 u96 96),(R (R Z6001 u68 68) u108 108)⟩,⟨(R u84 Z1024 84),(R u49 Z2531 49),(R Z4952 u87 87),(R u84 Z1024 84)⟩,⟨(R u29 Z1469 29),(R (R (R Z3234 u31 31) u61 61) u64 64),Z5120,(R u29 Z1469 29)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1976,Z3829,(R Z5598 u96 96)⟩,⟨(R u79 (R u75 Z556 75) 79),(R u109 Z2315 109),Z4350,(R (R Z6863 u68 68) u108 108)⟩,⟨Z1120,Z2628,(R Z4974 u87 87),Z1120⟩,⟨(R (R Z1628 u31 31) u64 64),Z3373,Z5148,(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),(R u103 Z2061 103),Z3883,(R Z5665 u91 91)⟩,⟨Z696,(R u109 Z2359 109),(R Z4515 u96 96),(R Z7626 u64 64)⟩,⟨(R u56 Z1216 56),Z2787,(R Z5007 u96 96),(R u56 Z1216 56)⟩,⟨Z1760,Z3505,(R Z5426 u87 87),Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1834,Z3642,Z5489⟩,⟨(R (R u72 (R (R Z404 u68 68) u71 71) 72) u80 80),Z2182,Z4095,(R (R Z5737 u96 96) u127 127)⟩,⟨Z926,(R u113 Z2513 113),(R Z4691 u127 127),Z7810⟩,⟨(R (R Z1383 u11 11) u31 31),(R (R Z3051 u91 91) u127 127),(R Z5101 u127 127),(R (R Z1383 u11 11) u31 31)⟩⟩,⟨⟨(R u65 Z67 65),Z1945,Z3738,(R (R (R Z5541 u87 87) u96 96) u127 127)⟩,⟨Z501,Z2255,Z4163,(R Z6541 u108 108)⟩,⟨(R u84 Z1033 84),(R u113 Z2556 113),Z4957,(R u84 Z1033 84)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z3318,(R Z5128 u91 91),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z165 u20 20),(R (R u103 (R Z2025 u71 71) 103) u111 111),Z3866,(R Z5603 u96 96)⟩,⟨Z579,(R u45 Z2330 45),(R Z4402 u87 87),(R (R Z7021 u64 64) u108 108)⟩,⟨(R (R Z1143 u85 85) u94 94),(R u113 Z2719 113),Z4986,(R (R Z1143 u85 85) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3413,Z5159,(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u72 Z286 72),(R u72 Z2069 72),Z3899,(R Z5674 u91 91)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z2381 u126 126),(R Z4531 u96 96),(R (R Z7672 u64 64) u108 108)⟩,⟨Z1309,(R u56 Z2847 56),Z5022,Z1309⟩,⟨(R Z1788 u39 39),Z3533,(R Z5444 u91 91),(R Z1788 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1838,Z3677,(R (R Z5510 u87 87) u96 96)⟩,⟨Z459,Z2210,(R Z4118 u127 127),Z5756⟩,⟨(R Z959 u20 20),(R u113 Z2517 113),Z4908,Z7835⟩,⟨Z1419,(R u124 (R Z3102 u108 108) 124),(R Z5105 u87 87),Z1419⟩⟩,⟨⟨(R u65 Z71 65),Z1957,Z3759,(R Z5554 u87 87)⟩,⟨Z506,(R u45 Z2297 45),(R Z4186 u127 127),Z6681⟩,⟨(R u29 Z1051 29),(R u49 Z2579 49),(R Z4965 u127 127),(R u29 Z1051 29)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3337,(R Z5133 u91 91),(R u62 (R u29 Z1504 29) 62)⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),Z2030,Z3875,Z5633⟩,⟨(R u16 Z584 16),(R u45 Z2334 45),Z4447,(R (R Z7166 u64 64) u71 71)⟩,⟨Z1158,(R u62 (R u56 Z2749 56) 62),(R Z4993 u91 91),Z1158⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3456,Z5173,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z290,(R u109 Z2110 109),Z4062,(R (R Z5701 u91 91) u127 127)⟩,⟨(R u16 Z793 16),Z2435,(R (R Z4550 u96 96) u127 127),Z7725⟩,⟨Z1321,(R u113 Z2927 113),(R Z5041 u127 127),Z1321⟩,⟨Z1818,Z3575,(R Z5454 u96 96),Z1818⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1869 u68 68) u108 108),Z3716,(R (R Z5523 u87 87) u91 91)⟩,⟨Z478,(R u75 Z2230 75),Z4138,Z5802⟩,⟨(R u84 Z1017 84),(R u49 Z2524 49),Z4912,(R Z7848 u64 64)⟩,⟨(R u84 Z1453 84),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z5110 u87 87),(R u84 Z1453 84)⟩⟩,⟨⟨(R u1 Z92 1),Z1971,Z3799,(R (R Z5576 u87 87) u127 127)⟩,⟨(R u79 (R u75 Z539 75) 79),(R u45 Z2305 45),(R Z4326 u96 96),(R (R Z6849 u68 68) u108 108)⟩,⟨Z1114,(R u113 Z2612 113),(R Z4969 u87 87),Z1114⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3353,(R Z5141 u96 96),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨(R Z269 u8 8),(R u56 Z2047 56),Z3879,(R (R Z5656 u91 91) u96 96)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u45 Z2338 45),(R Z4479 u91 91),Z7507⟩,⟨Z1201,(R (R Z2782 u120 120) u126 126),(R Z5002 u96 96),Z1201⟩,⟨Z1735,Z3471,(R Z5186 u127 127),Z1735⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z2151,(R Z4074 u91 91),(R Z5712 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z2483 u80 80) u108 108) u111 111),Z4595,Z7761⟩,⟨Z1353,(R u62 Z2964 62),(R Z5088 u87 87),Z1353⟩,⟨Z1825,Z3595,(R Z5459 u96 96),Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1831,Z3619,Z5475⟩,⟨(R (R u72 (R (R Z401 u68 68) u71 71) 72) u80 80),Z2170,Z4086,(R (R Z5724 u96 96) u127 127)⟩,⟨Z900,(R u113 Z2508 113),Z4655,Z7789⟩,⟨Z1362,Z3018,Z5095,Z1362⟩⟩,⟨⟨(R u1 Z41 1),(R u109 (R u103 Z1912 103) 109),Z3733,(R (R Z5535 u87 87) u96 96)⟩,⟨Z497,Z2247,Z4151,Z6353⟩,⟨(R u84 Z1026 84),(R u113 Z2551 113),(R Z4954 u91 91),(R u84 Z1026 84)⟩,⟨(R u29 Z1470 29),(R (R (R Z3235 u31 31) u61 61) u64 64),Z5122,(R u29 Z1470 29)⟩⟩,⟨⟨(R u65 Z130 65),(R u103 Z2009 103),Z3830,(R Z5599 u96 96)⟩,⟨(R (R u75 Z562 75) u91 91),(R u109 Z2322 109),Z4351,(R (R (R Z6868 u64 64) u68 68) u108 108)⟩,⟨Z1121,(R (R Z2652 u20 20) u60 60),(R (R Z4978 u87 87) u127 127),Z1121⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3382,Z5152,(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨Z281,(R u103 (R u72 Z2063 72) 103),Z3884,(R Z5666 u91 91)⟩,⟨Z715,(R u109 Z2360 109),(R Z4518 u96 96),Z7638⟩,⟨(R u84 (R u72 Z1239 72) 84),(R u56 Z2796 56),(R (R Z5011 u96 96) u127 127),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1761,Z3527,(R Z5432 u96 96),Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1835,Z3649,Z5494⟩,⟨(R (R u72 (R Z405 u68 68) 72) u80 80),(R Z2183 u108 108),Z4099,(R Z5738 u96 96)⟩,⟨Z934,(R u113 Z2514 113),(R Z4707 u127 127),(R Z7825 u108 108)⟩,⟨Z1413,(R u124 Z3089 124),(R Z5102 u87 87),Z1413⟩⟩,⟨⟨(R u65 Z68 65),Z1948,Z3739,(R Z5545 u87 87)⟩,⟨Z502,Z2257,Z4167,(R Z6573 u108 108)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R u113 Z2558 113),Z4959,(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u29 Z1501 29),Z3325,(R Z5129 u91 91),(R u29 Z1501 29)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R u103 (R Z2027 u71 71) 103) u111 111),Z3868,(R (R Z5607 u96 96) u127 127)⟩,⟨Z580,(R u45 Z2331 45),(R Z4403 u87 87),Z7029⟩,⟨(R Z1144 u85 85),Z2734,(R Z4990 u127 127),(R Z1144 u85 85)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3451,Z5160,(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u72 Z287 72),(R u72 Z2071 72),Z3955,(R Z5675 u91 91)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R u45 Z2383 45),(R Z4534 u96 96),Z7679⟩,⟨Z1311,(R u56 Z2859 56),Z5023,Z1311⟩,⟨(R u103 Z1796 103),Z3536,(R Z5448 u91 91),(R u103 Z1796 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1845,Z3707,(R Z5516 u87 87)⟩,⟨Z471,(R Z2211 u11 11),(R Z4119 u127 127),(R Z5760 u127 127)⟩,⟨(R Z960 u20 20),(R u113 Z2519 113),(R Z4909 u91 91),Z7844⟩,⟨Z1425,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z5106 u87 87),Z1425⟩⟩,⟨⟨Z88,Z1961,Z3762,(R Z5566 u87 87)⟩,⟨Z507,(R u45 Z2299 45),(R Z4187 u127 127),(R Z6685 u64 64)⟩,⟨Z1095,(R u49 Z2587 49),(R Z4966 u87 87),Z1095⟩,⟨(R u29 Z1505 29),Z3339,(R (R Z5137 u91 91) u127 127),(R u29 Z1505 29)⟩⟩,⟨⟨Z247,Z2041,Z3876,(R Z5646 u127 127)⟩,⟨Z585,(R u62 (R u45 Z2335 45) 62),Z4450,Z7283⟩,⟨Z1160,(R u56 Z2750 56),(R Z4996 u91 91),Z1160⟩,⟨Z1723,Z3458,(R Z5177 u127 127),Z1723⟩⟩,⟨⟨Z293,Z2133,Z4063,(R Z5708 u96 96)⟩,⟨(R u16 Z796 16),(R u16 Z2442 16),(R (R Z4551 u96 96) u127 127),(R Z7741 u108 108)⟩,⟨Z1322,Z2946,Z5042,Z1322⟩,⟨Z1822,Z3585,(R Z5455 u96 96),Z1822⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1870 u68 68) u108 108),Z3718,(R (R Z5526 u87 87) u91 91)⟩,⟨Z485,(R u75 Z2235 75),Z4139,(R Z5806 u127 127)⟩,⟨(R u84 Z1019 84),(R u49 Z2525 49),Z4915,(R u84 Z1019 84)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R u62 (R Z3183 u61 61) 62),(R (R Z5114 u87 87) u127 127),(R u124 (R u84 Z1454 84) 124)⟩⟩,⟨⟨(R u1 Z100 1),Z1972,Z3823,(R (R Z5580 u87 87) u127 127)⟩,⟨(R u79 (R u75 Z543 75) 79),(R u45 Z2306 45),(R Z4327 u96 96),(R Z6850 u68 68)⟩,⟨Z1117,(R u113 Z2613 113),(R Z4970 u87 87),Z1117⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3355,(R Z5142 u96 96),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨(R Z270 u8 8),(R u103 Z2057 103),Z3880,(R (R Z5657 u91 91) u96 96)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u62 (R u45 Z2339 45) 62),(R Z4487 u91 91),Z7559⟩,⟨Z1203,(R (R Z2784 u120 120) u126 126),(R Z5003 u96 96),Z1203⟩,⟨Z1736,Z3489,(R (R Z5419 u87 87) u91 91),Z1736⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z2157,(R Z4075 u91 91),(R (R Z5716 u96 96) u127 127)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2490 49),Z4599,(R Z7762 u64 64)⟩,⟨(R (R Z1354 u89 89) u94 94),(R u62 Z2965 62),(R Z5090 u91 91),(R (R Z1354 u89 89) u94 94)⟩,⟨Z1826,Z3596,(R (R Z5463 u96 96) u127 127),Z1826⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12984 ok12984)
