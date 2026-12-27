import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s24692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 846763051944411276) (lf 7896161322331974303790) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1130517868967493702) (lf 12819292319) (lf 12819292319)) (lf 1990885)) (node (node (lf 1122313) (lf 918841536031588368) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 1130522262853320712) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874766004360) (lf 90169349013516) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7449976939)) (node (node (lf 11745222791) (lf 13691805772) (lf 11745222791) (lf 11745222791)) (node (lf 4362477615) (lf 792718756500865044) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 135251742343216) (lf 5839167571) (lf 5839167571)) (lf 1085498367919587504)) (node (node (lf 117108525670533) (lf 6641539521041959993372) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 972867689868099620) (lf 135801968418983) (lf 135801968418983)) (lf 680011) (lf 3227913))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 105565330604086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868503918561476612) (lf 1130534362313244752) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7047258181)) (node (node (lf 11476787339) (lf 810737553593761820) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 16845471756) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 135249460641806) (lf 130306960629901) (lf 130306960629901)) (lf 132507057823949)) (node (node (lf 10035389090457605750796) (lf 6420241635954756255760) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783057) (lf 738675561106538518) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002018649834406036) (lf 7969741127546529169444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662549)) (node (node (lf 118207768879251) (lf 131951865233436) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 936839992360697894) (lf 499763) (lf 499763)) (lf 1663131) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 123158993305676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1468229558381068294) (lf 1130537662458789992) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 9003074085041038983332)) (node (node (lf 86321394720901) (lf 783720904101576748) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 1062934733606715404) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978771065159822) (lf 90170020102166) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175194343)) (node (node (lf 936845489248256140) (lf 8855355968876922372112) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282388627) (lf 11006148635) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 9003074048749571244070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577896681)) (node (node (lf 7896026205551422750854) (lf 123155906297886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 891809493645049904) (lf 2056371) (lf 2056371)) (lf 794719) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 7046750245) (lf 698140414741495816) (lf 7046750245) (lf 7046750245)) (node (lf 15637995657) (lf 127552476479496) (lf 15637995657) (lf 15637995657)) (lf 16577847527)) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 1130511268139532302) (lf 131403519221903) (lf 131403519221903)) (node (lf 1843409) (lf 129753378816036) (lf 1843409) (lf 1843409)) (lf 7584194641)) (node (node (lf 46732801187861) (lf 7822230218754297856024) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 16846225512) (lf 134702859460757) (lf 134702859460757)) (lf 14564384981) (lf 794689)) (node (node (lf 14563877001) (lf 8855355984270085161004) (lf 14563877001) (lf 14563877001)) (node (lf 12684992669) (lf 891820488761327684) (lf 12684992669) (lf 12684992669)) (lf 12986944728738600517712) (lf 3375413)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 8117414155484147122316) (lf 123156980039726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 1130533262130511942) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990887)) (node (node (lf 84122371432583) (lf 734172511369134104) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 1130533257969762312) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925323) (lf 108861046964236) (lf 1925323) (lf 1925323)) (lf 16040943819)) (node (node (lf 9346855575561) (lf 14228676692) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 1130512368053829652) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309215443) (lf 135253218738246) (lf 16309215443) (lf 16309215443)) (lf 1085497268139327664)) (node (node (lf 7822230220957885309074) (lf 7895981168451274506268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 1071946881670430756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 117659958689846) (lf 417827) (lf 417827)) (node (lf 14295867589) (lf 1044953871208480856) (lf 14295867589) (lf 14295867589)) (lf 7315693605)) (node (node (lf 24740957888523) (lf 963856087935901724) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915728511117) (lf 1130494775330652172) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 91269397528596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080994218402152652)) (node (node (lf 97316511015053) (lf 8264916043329066860560) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 1130500273559961622) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 8560081973902582349860) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 118207768879239) (lf 95668115193886) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 1044926383417786406) (lf 417835) (lf 417835)) (lf 6510321741) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1130537662727225452) (lf 15503909063) (lf 15503909063)) (lf 7047274567)) (node (node (lf 112710479126669) (lf 864785697394393132) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060943) (lf 1098963530625744908) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 114359276273686) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023)) (node (node (lf 1543675923) (lf 8855446040869469945872) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 16845684774) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 2023641)) (node (node (lf 48929945346057) (lf 7895990184446622285868) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 972874286937866288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 778271) (lf 3408169))) (node (node (node (lf 4765048839) (lf 3162487) (lf 4765048839) (lf 4765048839)) (node (lf 3288637449) (lf 747672307484549128) (lf 3288637449) (lf 3288637449)) (node (lf 15638143173) (lf 6125057697579801018376) (lf 15638143173) (lf 15638143173)) (lf 16577781927)) (node (node (lf 87420906365067) (lf 13087719478) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 1044920335231418382) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206673) (lf 96768163708966) (lf 15101206673) (lf 15101206673)) (lf 62129454063665)) (node (node (lf 83418980840616371656237060) (lf 100065759117336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424633159703) (lf 16846274670) (lf 65424633159703) (lf 65424633159703)) (lf 1777879) (lf 3195139)) (node (node (lf 253979) (lf 8855446056262632734764) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 972885282054144068) (lf 4362592287) (lf 4362592287)) (lf 123709958095056) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 105565196386356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1130538759688732742) (lf 565315) (lf 565315)) (lf 1925315)) (node (node (lf 9731907717) (lf 918841536568459288) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 1130537656016338952) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 135249326424076) (lf 42336231399437) (lf 42336231399437)) (lf 13429734148749317144652)) (node (node (lf 44531361898505) (lf 15033983072) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 1044920335634071572) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 127557845188696) (lf 48933972254741) (lf 48933972254741)) (lf 16309182643)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953510041) (lf 792724797103849499) (lf 12953510041) (lf 12953510041)) (lf 1827027) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3342681) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 112163071557696) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 1130534362850115672) (lf 14295801989) (lf 14295801989)) (lf 15638241477)) (node (node (lf 42334217805837) (lf 774708756708950046) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1130511268005314572) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 118757188632596) (lf 14027382927) (lf 14027382927)) (lf 1067481769849749676)) (node (node (lf 114910844559503) (lf 8264925050528321617936) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080961229026328720) (lf 936833944711200790) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426915254295) (lf 8707908128071660404772) (lf 65426915254295) (lf 65426915254295)) (lf 7986667575)) (node (node (lf 100615985488007) (lf 8265006123018195828766) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 1071947981182058534) (lf 1548459) (lf 1548459)) (lf 6241755165) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027382981) (lf 78074452492296) (lf 14027382981) (lf 14027382981)) (lf 7449927719)) (node (node (lf 112711552835717) (lf 963877534184423468) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 10403037198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271053890756684) (lf 7969732112650693017622) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 62129856946257)) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 11363464594523139899412) (lf 16845930564) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53332287348761) (lf 1908953)) (node (node (lf 1261056275853262868) (lf 8264952087519248678956) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4094074925) (lf 1062946279485440048) (lf 4094074925) (lf 4094074925)) (lf 1827031) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 1333091880531165192) (lf 1130500272620437512) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 14564335753) (lf 6494001586253917896712) (lf 14564335753) (lf 14564335753)) (lf 16175145191)) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 1130534357884059662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 130853024677926) (lf 14027432081) (lf 14027432081)) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 8265096191712208519192) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 16846340214) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1777877) (lf 3318163)) (node (node (lf 1269899) (lf 7084369475098456277038) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 1062957274601717828) (lf 516151) (lf 516151)) (lf 876645) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 117659824472116) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 1130531063778312272) (lf 1663171) (lf 1663171)) (lf 8929278100447367282850)) (node (node (lf 1138699) (lf 10939990040) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1130481581190922252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 8707800028486463782924) (lf 59928820162573) (lf 59928820162573)) (lf 13429734148748914294828)) (node (node (lf 44533509398541) (lf 7895891089861657165840) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446929) (lf 1098963531162615828) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 135255768875116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1675403390463279156)) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581237) (lf 882796796832153638) (lf 1581237) (lf 1581237)) (lf 1728715) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 1062977065811017832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901)) (node (node (lf 95117487743115) (lf 963857187447529502) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 1130517865075179532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040648847) (lf 8707601874500905631764) (lf 16040648847) (lf 16040648847)) (lf 7449927727)) (node (node (lf 114910844559497) (lf 8265006115321614434320) (lf 114910844559497) (lf 114910844559497)) (node (lf 3691421747) (lf 1071941933532561430) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 8560081975002093977638) (lf 135804116164807) (lf 135804116164807)) (lf 16577781975)) (node (node (lf 7895918115861830975622) (lf 7896161313535881281566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 1107976778201088038) (lf 1564843) (lf 1564843)) (lf 14832804045) (lf 3473695))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981061849222) (lf 698136016694919176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335815) (lf 91268592222216) (lf 14564335815) (lf 14564335815)) (lf 16040927463)) (node (node (lf 7527046280383705464964) (lf 13087637548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 1130494775464869902) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712333) (lf 108862657576996) (lf 1712333) (lf 1712333)) (lf 62129856716849)) (node (node (lf 15944596496403) (lf 8264916047727113371672) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058213) (lf 16846028880) (lf 12685058213) (lf 12685058213)) (lf 1549291054346977304) (lf 974959)) (node (node (lf 10268893333) (lf 8265006130714777223212) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 1098975076504469552) (lf 12953559213) (lf 12953559213)) (lf 53332690018385) (lf 3359023))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 1130512367248523272) (lf 3154485291) (lf 3154485291)) (node (lf 972891882010476680) (lf 8560081958509419560968) (lf 972891882010476680) (lf 972891882010476680)) (lf 16175145189)) (node (node (lf 10671480971) (lf 963882483530252364) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 10403086356) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 114361021104176) (lf 15101206673) (lf 15101206673)) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282290327) (lf 792723704772952100) (lf 12282290327) (lf 12282290327)) (lf 15101272217) (lf 3482023)) (node (node (lf 10478164998020038606868) (lf 105564793733166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 1098986071620747332) (lf 12953575607) (lf 12953575607)) (lf 942187) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 990878240020267148) (lf 116559910174766) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 1130522267014070342) (lf 12819226783) (lf 12819226783)) (lf 1876163)) (node (node (lf 1140924423) (lf 1080971122617221136) (lf 1140924423) (lf 1140924423)) (node (lf 15772016811) (lf 1044920334828765192) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 91268860657676) (lf 1679563) (lf 1679563)) (lf 16040960235)) (node (node (lf 11745353871) (lf 963886874261880867) (lf 11745353871) (lf 11745353871)) (node (lf 3288719377) (lf 1130500273425743892) (lf 3288719377) (lf 3288719377)) (node (lf 14430150867) (lf 134153572876356) (lf 14430150867) (lf 14430150867)) (lf 8892402629997261095088)) (node (node (lf 117110136348821) (lf 6715326497336932417564) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 1044925283906158628) (lf 135801968418967) (lf 135801968418967)) (lf 679963) (lf 3260681))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 112162400469046) (lf 303139) (lf 303139)) (node (lf 11953940561512599404548) (lf 1130537660848177232) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7047258149)) (node (node (lf 13624270987) (lf 819744752848519196) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 738675560435449868) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 8707601871202370748430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823917)) (node (node (lf 10035389090457605750792) (lf 7084324422609508073488) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607919) (lf 747682760361295894) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 8707610890496253411364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662517)) (node (node (lf 87421443301511) (lf 8264916051025648255006) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 1130517866820010022) (lf 499755) (lf 499755)) (lf 9224371956932425629850) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 131955086458956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504384708614) (lf 1108013062084804712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1892455)) (node (node (lf 95117487743109) (lf 878297596391964716) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060971) (lf 1130533258238197772) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978771065127054) (lf 91269531746326) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 132507192058031)) (node (node (lf 936845489248256136) (lf 112159850332176) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308953267) (lf 11007123492) (lf 16308953267) (lf 16308953267)) (lf 9076798002144061571222) (lf 2023669)) (node (node (lf 1253401) (lf 131951999451166) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 1130512369932877872) (lf 1400987) (lf 1400987)) (lf 6510338079) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3195253) (lf 4764852231) (lf 4764852231)) (node (lf 3288653833) (lf 10402988040) (lf 3288653833) (lf 3288653833)) (node (lf 14564335813) (lf 129751499767816) (lf 14564335813) (lf 14564335813)) (lf 16040911047)) (node (node (lf 25840603766799) (lf 963870386754863158) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 1130512367651176462) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974481) (lf 130852890460196) (lf 1974481) (lf 1974481)) (lf 62129722499121)) (node (node (lf 83418980732527781374738436) (lf 8264952076524132401176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 15838961772) (lf 134702322458773) (lf 134702322458773)) (lf 119311441764505) (lf 7584096321)) (node (node (lf 972861642219094152) (lf 112161729380396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864795044384964764) (lf 1130512371275055172) (lf 864795044384964764) (lf 864795044384964764)) (lf 1013431976714764496) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 131953073193006) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 1071965573368102982) (lf 12953575601) (lf 12953575601)) (lf 1892547)) (node (node (lf 9731907719) (lf 774708756306296856) (lf 9731907719) (lf 9731907719)) (node (lf 26941055082509) (lf 1071941932593037320) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 114358605185036) (lf 1663115) (lf 1663115)) (lf 9224444023324234301610)) (node (node (lf 26939175854093) (lf 1080981571400237142) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 1130517865612050452) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 127557308317776) (lf 14430134419) (lf 14430134419)) (lf 7986913395)) (node (node (lf 7822230218758660702340) (lf 94568469331996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953510069) (lf 1098968479434702884) (lf 12953510069) (lf 12953510069)) (lf 1810635) (lf 3162383))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 8855446061760190873654) (lf 1351843) (lf 1351843)) (node (lf 15369609413) (lf 1130531064315183192) (lf 15369609413) (lf 15369609413)) (lf 7852564549)) (node (node (lf 24740957921293) (lf 1080971123422527516) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 792718755963994124) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 96766955749396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1080994218402152620)) (node (node (lf 114908697059469) (lf 94567664025616) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030833297) (lf 882790749182656534) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587159) (lf 8560181053094384680996) (lf 48934106587159) (lf 48934106587159)) (lf 134705544077493)) (node (node (lf 118209782161559) (lf 98966650126366) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 1130531060959739942) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6510321693) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 131955623329876) (lf 3691372583) (lf 3691372583)) (node (lf 14430036103) (lf 1108016360619688046) (lf 14430036103) (lf 14430036103)) (lf 7047274535)) (node (node (lf 112711552868493) (lf 918828892922937388) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810447) (lf 1130537656284774412) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 118757322850326) (lf 53331750395921) (lf 53331750395921)) (lf 1080995317913796782)) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 11812429872) (lf 29140480991253) (lf 29140480991253)) (lf 1777753) (lf 16443580633)) (node (node (lf 48929945329673) (lf 8264925065921484406828) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 1130522265537675312) (lf 4362575925) (lf 4362575925)) (lf 15101321431) (lf 3424553))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 7046832165) (lf 747682759421771784) (lf 7046832165) (lf 7046832165)) (node (lf 14564237449) (lf 6493992579054663139336) (lf 14564237449) (lf 14564237449)) (lf 15503777959)) (node (node (lf 9731956875) (lf 954870336271843392) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 1130531059349127182) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 114360350015526) (lf 16174948497) (lf 16174948497)) (lf 7583965233)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437260579116744491030) (lf 16375832692) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14564384921) (lf 3219847)) (node (node (lf 1286299) (lf 123156845821996) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 1130522266879852612) (lf 532543) (lf 532543)) (lf 123709958062288) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399830) (lf 112162266251316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 972891879123910736) (lf 581699) (lf 581699)) (lf 1925283)) (node (node (lf 10268778629) (lf 954852741401444376) (lf 10268778629) (lf 10268778629)) (node (lf 90671650296583557193433100) (lf 1107970729612066824) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 6125057699778824273932) (lf 59928820162629) (lf 59928820162629)) (lf 13429734148749317144620)) (node (node (lf 44533509398543) (lf 16107462768) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477585) (lf 1130531059751780372) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610133) (lf 135254426697816) (lf 64327403610133) (lf 64327403610133)) (lf 9224480056519836713138)) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581239) (lf 792724804284579878) (lf 1581239) (lf 1581239)) (lf 1827019) (lf 3440913))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1098997066737025112) (lf 15369543813) (lf 15369543813)) (lf 15638241445)) (node (node (lf 81000833945388945089052676) (lf 783715955963707422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 891797947766325260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 127553281785876) (lf 16040730767) (lf 16040730767)) (lf 1080994217999302828)) (node (node (lf 97316510998665) (lf 95667175669776) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080969475564880016) (lf 1130517865746268182) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65426780905495) (lf 8781695104366632828964) (lf 65426780905495) (lf 65426780905495)) (lf 13798700558169410289718)) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 1130534359494672422) (lf 1548443) (lf 1548443)) (lf 15101305045) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 131956428636256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564253893) (lf 81372987424776) (lf 14564253893) (lf 14564253893)) (lf 7986798663)) (node (node (lf 112711552966797) (lf 1080958479508570156) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 16845488142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791060496) (lf 91270471270436) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 62129856946225)) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785700) (lf 13288824902) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 53332287332377) (lf 135256306680024)) (node (node (lf 1261056275853262856) (lf 8855247897879028072492) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4094074909) (lf 1130533260654116912) (lf 4094074909) (lf 4094074909)) (lf 14967038111) (lf 3440941))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 1333122667527847944) (lf 882790748243132424) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 15638077577) (lf 7969741112153366380552) (lf 15638077577) (lf 15638077577)) (lf 16175145191)) (node (node (lf 10671497359) (lf 954875276826345507) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651726) (lf 1098963530759962638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353741) (lf 135251071254566) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074449)) (node (node (lf 117108525670547) (lf 8855392002071987912728) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 747687700647411739) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14564368537) (lf 3326211)) (node (node (lf 1286173) (lf 7896026214343152943150) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1130533261996294212) (lf 4228243487) (lf 4228243487)) (lf 942181) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 123157382692916) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 1062963871671484496) (lf 1728707) (lf 1728707)) (lf 1876069)) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 698139315498287116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 90169483231246) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101)) (node (node (lf 44533509398537) (lf 83572547584016) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751783085) (lf 1130537656821645332) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 135255903092846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1675403390463148084)) (node (node (lf 84023517546404981246148614) (lf 116558702215196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482905) (lf 1130511269750145062) (lf 1482905) (lf 1482905)) (lf 2056403) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 8855392030659290234956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1130533264412213352) (lf 1630279) (lf 1630279)) (lf 16443547845)) (node (node (lf 112709673787531) (lf 1080971123556745246) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 972862741059141644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159878) (lf 9002749779680795328532) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 13503521126143666995246)) (node (node (lf 792713258540826760) (lf 105562780467216) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 1098963531296833558) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 8707745999584586399782) (lf 135804653068487) (lf 135804653068487)) (lf 16577781943)) (node (node (lf 7896026205551489900690) (lf 116558836432926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564827) (lf 1130538757541249062) (lf 1564827) (lf 1564827)) (lf 14832803997) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1130481580922486792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077639) (lf 96766150443016) (lf 15638077639) (lf 15638077639)) (lf 16577798375)) (node (node (lf 7527046286980976582794) (lf 11678277678) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 792718756098211854) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 114360215797796) (lf 15101206733) (lf 15101206733)) (lf 7584194665)) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 14496784472) (lf 12148056213) (lf 12148056213)) (lf 1549291054346960920) (lf 1720439936224313406)) (node (node (lf 10268893321) (lf 105564659515436) (lf 10268893321) (lf 10268893321)) (node (lf 12953559197) (lf 1130537658700693552) (lf 12953559197) (lf 12953559197)) (lf 6510321753) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 936833943771676680) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476048404616) (lf 8560262102494514708488) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1908965)) (node (node (lf 11745222795) (lf 1080976068271767587) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 738675560972320788) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 118759067680816) (lf 16174948497) (lf 16174948497)) (lf 132507057660081)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577388711) (lf 882795697320525860) (lf 16577388711) (lf 16577388711)) (lf 1777817) (lf 3514795)) (node (node (lf 10478164998020038606860) (lf 7822338317239982850094) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 1130537660042870852) (lf 12953575599) (lf 12953575599)) (lf 106994141370981130044981282) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 990895282651873428) (lf 117659421818926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864796144030826654) (lf 1044943975603830854) (lf 864796144030826654) (lf 864796144030826654)) (lf 1876131)) (node (node (lf 1677860873) (lf 10939924496) (lf 1677860873) (lf 1677860873)) (node (lf 8633859947400709554314) (lf 1130531058946473992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 96766418878476) (lf 15772262603) (lf 15772262603)) (lf 15906726091)) (node (node (lf 6420178585566483398790) (lf 963886881576763476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 882790749048438804) (lf 7583703087) (lf 7583703087)) (node (lf 16309199059) (lf 135253084520516) (lf 16309199059) (lf 16309199059)) (lf 1085498367919390896)) (node (node (lf 6641530511650192507012) (lf 86871887822876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 1062939682415673380) (lf 135802505322663) (lf 135802505322663)) (lf 12765570287955020955674) (lf 3326217))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 116560447045686) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 1107999867945271376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7852630117)) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 747674506507804684) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 82473304375316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057627309)) (node (node (lf 10035389090457605734408) (lf 7527046280379342618640) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030849681) (lf 1130494776001740822) (lf 132503030849681) (lf 132503030849681)) (node (lf 9003002017000365523092) (lf 7305703376888051138596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443547861)) (node (node (lf 100615985504407) (lf 94568603549726) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 972868789379727398) (lf 516147) (lf 516147)) (lf 1810525) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 8855401042256591503444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1761479) (lf 1071986464089030764) (lf 1761479) (lf 1761479)) (lf 7449944167)) (node (node (lf 112709673787525) (lf 810742501865848876) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189316623) (lf 1071941932861472780) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 96767089967126) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194287)) (node (node (lf 936845489248239752) (lf 116557896908816) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308920467) (lf 16845668388) (lf 16308920467) (lf 16308920467)) (lf 9076770979996205891734) (lf 16577798361)) (node (node (lf 13745439023113) (lf 7084333445201925619756) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 936845489918836784) (lf 2056363) (lf 2056363)) (lf 778327) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 7046832167) (lf 16845438984) (lf 7046832167) (lf 7046832167)) (node (lf 15638077637) (lf 130851011411976) (lf 15638077637) (lf 15638077637)) (lf 16040911015)) (node (node (lf 9961376916589078724614) (lf 963877534855512118) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384971431) (lf 972862741193359374) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712273) (lf 134151425392676) (lf 1712273) (lf 1712273)) (lf 7584161873)) (node (node (lf 83418980840616371656237074) (lf 98966247473176) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857884217955877012) (lf 16846258284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101272279) (lf 3162371)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 936856485035114564) (lf 4362592311) (lf 4362592311)) (lf 1013431976714764496) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 34636696838159) (lf 100067638165556) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559217) (lf 1130534361642156102) (lf 12953559217) (lf 12953559217)) (lf 1892515)) (node (node (lf 10268778631) (lf 878307490654584856) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 1130534357481406472) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 127552744914956) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 44531361898509) (lf 14362632278) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 972862741596012564) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 129756331606096) (lf 1744981) (lf 1744981)) (lf 16577880275)) (node (node (lf 7822230220957885309060) (lf 7527055294175667142684) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405017) (lf 1107975676205760539) (lf 12282405017) (lf 12282405017)) (lf 2056413) (lf 3244303))) (node (node (node (lf 872488965) (lf 3211609) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (node (lf 13758931077) (lf 1130533263338471512) (lf 13758931077) (lf 13758931077)) (lf 6778560549)) (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 1130500272888872972) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 107762072190996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855504637150434525356)) (node (node (lf 97316511015049) (lf 7084333429808762830864) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 1130511268676403222) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426915254343) (lf 8707755005684329529380) (lf 65426915254343) (lf 65426915254343)) (lf 1103514964915290292)) (node (node (lf 100615985488019) (lf 8264961087021922041886) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1062940781927301158) (lf 1564861) (lf 1564861)) (lf 6241820749) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3260777) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8855446079352376918102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 76974940848136) (lf 15503909063) (lf 15503909063)) (lf 7986864231)) (node (node (lf 95118293049477) (lf 918841537910636588) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049777679) (lf 1107970729880502284) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 135249997512726) (lf 62127843418129) (lf 62127843418129)) (lf 1974385)) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 16845766704) (lf 64324987412517) (lf 64324987412517)) (lf 53332287348821) (lf 2007273)) (node (node (lf 1261021641035644936) (lf 95669054717996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575917) (lf 1044931880975925296) (lf 4362575917) (lf 4362575917)) (lf 1843423) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 7046733833) (lf 1130494775062216712) (lf 7046733833) (lf 7046733833)) (node (lf 15637979273) (lf 7969732104954111623176) (lf 15637979273) (lf 15637979273)) (lf 1908841)) (node (node (lf 87420906365063) (lf 963877535526600768) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 1130533258372415502) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 118758396592166) (lf 15101206733) (lf 15101206733)) (lf 132507192107241)) (node (node (lf 99516071190675) (lf 112160387203096) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 16846323828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14564384921) (lf 3260675)) (node (node (lf 1302683) (lf 131952938975276) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 1044942876092203076) (lf 4228309039) (lf 4228309039)) (lf 123709823844560) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399822) (lf 8855392017465150701620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1130522267685158992) (lf 1614019) (lf 1614019)) (lf 1990851)) (node (node (lf 10268844169) (lf 954870333587488792) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651620) (lf 1130538755527983112) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 8560027917512914272268) (lf 44535388872717) (lf 44535388872717)) (lf 110016382146554406048989228)) (node (node (lf 26939175837705) (lf 16107724912) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583834161) (lf 1130533258775068692) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 129757942218856) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499289) (lf 1130500274633703462) (lf 1499289) (lf 1499289)) (lf 2056415) (lf 3457297))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 3557138469) (lf 117660629778496) (lf 3557138469) (lf 3557138469)) (node (lf 125908377247941) (lf 1130537661385048152) (lf 125908377247941) (lf 125908377247941)) (lf 16443613413)) (node (node (lf 81000834017446539126980612) (lf 819744752982736926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1130512367516958732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13624729743) (lf 134150351650836) (lf 13624729743) (lf 13624729743)) (lf 1957999)) (node (node (lf 114908697043081) (lf 98965710602256) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564863632) (lf 972862741730230294) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511432038939215151126) (lf 9003074047650059616292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880279)) (node (node (lf 118209782210711) (lf 8265060166213724373022) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 1098969578946330662) (lf 2056381) (lf 2056381)) (lf 15101305037) (lf 3408159))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652258) (lf 698134917183275016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15637995717) (lf 82472499068936) (lf 15637995717) (lf 15637995717)) (lf 7986798631)) (node (node (lf 6346382602072256233604) (lf 1080971124496269356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 738675560569667598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052884082704) (lf 96768029491236) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 62129856913489)) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764785684) (lf 16845946950) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1549291054346977364) (lf 2056435)) (node (node (lf 1261056275853246472) (lf 98967589650476) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4094009373) (lf 1071953478740197424) (lf 4094009373) (lf 4094009373)) (lf 1826975) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1333122667527831560) (lf 1130511267736879112) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15638143113) (lf 8707610875103090622472) (lf 15638143113) (lf 15638143113)) (lf 1908967)) (node (node (lf 11745239183) (lf 954875282128011340) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 698140415546802196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 107763951239216) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074417)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388647) (lf 747687708499165220) (lf 12282388647) (lf 12282388647)) (lf 14564368537) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 8264961095818015064110) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516143) (lf 1071964473856475204) (lf 516143) (lf 516143)) (lf 876647) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 131953475846196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 1130533262801600592) (lf 1613893) (lf 1613893)) (lf 7315726437)) (node (node (lf 5033287691) (lf 734173611149213724) (lf 5033287691) (lf 5033287691)) (node (lf 97318390292645) (lf 698140415009931276) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 91268994875406) (lf 130306155323533) (lf 130306155323533)) (lf 132507057873069)) (node (node (lf 10035244958226898321416) (lf 85771570872336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524526737) (lf 1107970730417373204) (lf 97318524526737) (lf 97318524526737)) (node (lf 9003002018649834406084) (lf 135256305746036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724904574675183108148)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (node (lf 1581209) (lf 891803996086911014) (lf 1581209) (lf 1581209)) (lf 1728667) (lf 3162391))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 116561923440716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229559387742274) (lf 1071984265065775208) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 16443547813)) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 1044920335097200652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999913480043151502) (lf 9076536755975767752724) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175194347)) (node (node (lf 936828446616682632) (lf 7822338300747308433424) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 1130537656955863062) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 8560262118987189125158) (lf 135804116066455) (lf 135804116066455)) (lf 16577650871)) (node (node (lf 7896026202252887867526) (lf 117658348077086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 882802294390292528) (lf 2056383) (lf 2056383)) (lf 14832738461) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 3288653861) (lf 698139315229851656) (lf 3288653861) (lf 3288653861)) (node (lf 14027382921) (lf 114358336749576) (lf 14027382921) (lf 14027382921)) (lf 15638257863)) (node (node (lf 7527046286980775231620) (lf 13087653934) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 1130500273023090702) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 118758262374436) (lf 16174948557) (lf 16174948557)) (lf 62129722695761)) (node (node (lf 46731190542357) (lf 7527055291976643887128) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154597) (lf 16846094424) (lf 16443154597) (lf 16443154597)) (lf 123709622509781) (lf 925793)) (node (node (lf 119307280507017) (lf 7822338316140471222316) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 1107982275759226928) (lf 12685058221) (lf 12685058221)) (lf 6510321745) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 1130517864806744072) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874094915720) (lf 8707908112678497615880) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1974505)) (node (node (lf 96217938911367) (lf 1080976073842098252) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 747682760227078164) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353681) (lf 127555160834096) (lf 132506252353681) (lf 132506252353681)) (lf 132506789224625)) (node (node (lf 117108257235077) (lf 6346391615862070296604) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577388695) (lf 891802896575283236) (lf 16577388695) (lf 16577388695)) (lf 778333) (lf 3178761)) (node (node (lf 85837127663780156267462668) (lf 7896125293534955274286) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 1107993270875504708) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 990895282651873420) (lf 8855446057362144362542) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 1130531063107223622) (lf 1581121) (lf 1581121)) (lf 1925351)) (node (node (lf 9739988966106397196292) (lf 13087408144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 1062934733338279944) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 107761535320076) (lf 13758980235) (lf 13758980235)) (lf 15906726059)) (node (node (lf 1187857) (lf 14228414548) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 891797948303196180) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 118760544075846) (lf 14295916691) (lf 14295916691)) (lf 1085498367650955440)) (node (node (lf 7822122132367603810436) (lf 7527046286976412385308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 1071946878649925659) (lf 135801968320663) (lf 135801968320663)) (lf 1827037) (lf 3195149))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 8855401025763917086774) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 1130538760359821392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637)) (node (node (lf 1155085) (lf 918823944650850332) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 747682759690207244) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 90169885884436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307497500845)) (node (node (lf 79724190736521) (lf 7895981161854204739600) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 792718756635082774) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 7969786163542802956324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443547829)) (node (node (lf 118208171548823) (lf 8264925058224903012382) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 1130522264866586662) (lf 516139) (lf 516139)) (lf 6510321749) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1892551) (lf 1130534364192292972) (lf 1892551) (lf 1892551)) (lf 7986815079)) (node (node (lf 95118293082253) (lf 819749701120606252) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060967) (lf 1130534357749841932) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 108861718052886) (lf 1712209) (lf 1712209)) (lf 16040943791)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 11141341222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9076798002144061472918) (lf 2023657)) (node (node (lf 48929945346069) (lf 7527055302971760164908) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056347) (lf 1130517867491098672) (lf 2056347) (lf 2056347)) (lf 6376054815) (lf 3375401))) (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (node (lf 7046750217) (lf 738675560167014408) (lf 7046750217) (lf 7046750217)) (node (lf 14027366537) (lf 135249057988616) (lf 14027366537) (lf 14027366537)) (lf 16577781959)) (node (node (lf 9961448974183116652550) (lf 12215148598) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 1130522263255973902) (lf 105015105872015) (lf 105015105872015)) (node (lf 16175079633) (lf 135250937036836) (lf 16175079633) (lf 16175079633)) (lf 7584161841)) (node (node (lf 83418980840614172431630340) (lf 7896026202248525037592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 15973179502) (lf 1499191) (lf 1499191)) (lf 123709622509721) (lf 3187075)) (node (node (lf 237595) (lf 117659287601196) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 1130517868833275972) (lf 4362592303) (lf 4362592303)) (lf 123709958095064) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 10551816850382935736334) (lf 8265006135112823734324) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115624304816) (lf 1130537660177088582) (lf 106115624304816) (lf 106115624304816)) (lf 1990891)) (node (node (lf 84122371432581) (lf 918823944382414872) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 1098963530357309448) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 129751768203276) (lf 44535388921925) (lf 44535388921925)) (lf 62129722466349)) (node (node (lf 26939175854089) (lf 15033720928) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703085) (lf 1130522263658627092) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 135253889826896) (lf 64327403610181) (lf 64327403610181)) (lf 16577880243)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 1499317) (lf 1107975678689460260) (lf 1499317) (lf 1499317)) (lf 1810587) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 131953610063926) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 1071975468972752984) (lf 15369674949) (lf 15369674949)) (lf 15906709733)) (node (node (lf 42334217707533) (lf 13087506460) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 882790748511567884) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730823) (lf 114359142055956) (lf 16040730823) (lf 16040730823)) (lf 1080994218401956012)) (node (node (lf 114908697059465) (lf 7527055287578597376016) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912544912) (lf 891797948437413910) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 8560262117887677497380) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 118208171532435) (lf 100066161770526) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1130533259983028262) (lf 1548467) (lf 1548467)) (lf 6241820701) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 6051162634893771505672) (lf 14430036103) (lf 14430036103)) (lf 7449927751)) (node (node (lf 112710479093893) (lf 963864884028997667) (lf 112710479093893) (lf 112710479093893)) (node (lf 91276186993368266130636814) (lf 698139315632504846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 6493992586751244533782) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946281)) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 13154607172) (lf 64324987297813) (lf 64324987297813)) (lf 48934106603545) (lf 2007257)) (node (node (lf 10330573011789929414664) (lf 7822230229749414133804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 1130531061630828592) (lf 4362575901) (lf 4362575901)) (lf 15101321375) (lf 3375405))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 7046832137) (lf 792718755695558664) (lf 7046832137) (lf 7046832137)) (node (lf 15638143185) (lf 8707601867903835865096) (lf 15638143185) (lf 15638143185)) (lf 1621357445551800420)) (node (node (lf 9731956871) (lf 12886237248) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 1071941932995690510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 127554489745446) (lf 16174948557) (lf 16174948557)) (lf 132507192107217)) (node (node (lf 117108257235091) (lf 7896161310237346398232) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 16510050422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101272277) (lf 3285391)) (node (node (lf 1269907) (lf 98967723868206) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1130531062973005892) (lf 4228309023) (lf 4228309023)) (lf 843877) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 116560312827956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 1044949473161969744) (lf 1630403) (lf 1630403)) (lf 1990819)) (node (node (lf 684626317392527492) (lf 1080971123154092056) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421184014633310388236) (lf 698136016963354636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59929625501773) (lf 8707610877302113878028) (lf 59929625501773) (lf 59929625501773)) (lf 13429734148749316948012)) (node (node (lf 44531361882121) (lf 7822104113566684741648) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 1071941933398343700) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632900) (lf 135255500439656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1675403390463279188)) (node (node (lf 30238650327059) (lf 8855355975473992138780) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953493657) (lf 882796790993436699) (lf 12953493657) (lf 12953493657)) (lf 1826971) (lf 3490065))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 1130538760896692312) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933)) (node (node (lf 86321394720907) (lf 878307491057238046) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 936833944040112140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966907023) (lf 135249863294996) (lf 14966907023) (lf 14966907023)) (lf 7584210991)) (node (node (lf 114910844559501) (lf 100065222246416) (lf 114910844559501) (lf 114910844559501)) (node (lf 1466419) (lf 1044920335768289302) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 7969786164642314584102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577880247)) (node (node (lf 6715326495144419672198) (lf 112160789856286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 1130537658029604902) (lf 1564851) (lf 1564851)) (lf 15101304989) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583015338118) (lf 1130480481410842632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13356277897) (lf 90169080578056) (lf 13356277897) (lf 13356277897)) (lf 6912794663)) (node (node (lf 7526974222789667537028) (lf 11544059948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524510375) (lf 747682759824424974) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513271053890756624) (lf 107763145932836) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 62129856913457)) (node (node (lf 1220629) (lf 7895981166252251250712) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 13959913552) (lf 12148170917) (lf 12148170917)) (lf 1549287205854937112) (lf 2056427)) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1130534360165761072) (lf 12953559221) (lf 12953559221)) (lf 1843297) (lf 3506477))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 891797947497889800) (lf 1400875) (lf 1400875)) (node (lf 1044953874766020804) (lf 7969786148149640167432) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16175145189)) (node (node (lf 96217938911371) (lf 954875284275494988) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 1130485979774369812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 108863462883376) (lf 16175079633) (lf 16175079633)) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292327) (lf 792723697592205339) (lf 12819292327) (lf 12819292327)) (lf 1843417) (lf 3449251)) (node (node (lf 10478164980977407000588) (lf 8265006131814288850990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516127) (lf 1130534361507938372) (lf 516127) (lf 516127)) (lf 942183) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 8265006136212335362102) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565911115702338) (lf 1071971070926241872) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 7852597349)) (node (node (lf 9597722763) (lf 783715955829489692) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 10403020812) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 114358739402766) (lf 130305886822541) (lf 130305886822541)) (lf 130307900154029)) (node (node (lf 10035389073414974177288) (lf 86871082516496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132503030849709) (lf 10403102742) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117540287063797563540) (lf 6494001601647080685604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1675403389523623988)) (node (node (lf 100615582834835) (lf 123155772080156) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565331554456) (lf 1130512369261789222) (lf 105565331554456) (lf 105565331554456)) (lf 2056395) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 117661435084876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1468220762288046086) (lf 1130534363923857512) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 15369543845)) (node (node (lf 112710479093899) (lf 13087522846) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 1130531059214909452) (lf 1433647) (lf 1433647)) (node (lf 1071971074081079438) (lf 8707610881700160389140) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507192090799)) (node (node (lf 7674638247921714299016) (lf 7896125277042280857616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 1107970730551590934) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 8707908129171172032550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1112522164304265398)) (node (node (lf 7896026205551489900678) (lf 8855446048566051340318) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 1130511270421233712) (lf 1466523) (lf 1466523)) (lf 6510338135) (lf 3195173))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 2617548809) (lf 1130484879457419272) (lf 2617548809) (lf 2617548809)) (node (lf 14564253833) (lf 118756383326216) (lf 14564253833) (lf 14564253833)) (lf 15638257831)) (node (node (lf 7527046286980976582788) (lf 918833290969448500) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015240155279) (lf 882790748645785614) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 127554355527716) (lf 14027432081) (lf 14027432081)) (lf 62129722695729)) (node (node (lf 46732801155093) (lf 95667712540696) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 15570526312) (lf 16443154581) (lf 16443154581)) (lf 14564384981) (lf 925761)) (node (node (lf 10268876937) (lf 7896125292435443646508) (lf 10268876937) (lf 10268876937)) (node (lf 12685058205) (lf 1130538758212337712) (lf 12685058205) (lf 12685058205)) (lf 6510288977) (lf 3506479))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 972862740790706184) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874766020744) (lf 78074720927756) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1925227)) (node (node (lf 10671480967) (lf 13691543628) (lf 10671480967) (lf 10671480967)) (node (lf 26941189365777) (lf 1130494775867523092) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 129754184122416) (lf 1728595) (lf 1728595)) (lf 1085498367919587536)) (node (node (lf 99516339626117) (lf 6420178592157042720796) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 1130512369127571492) (lf 100617327796375) (lf 100617327796375)) (lf 761931) (lf 3211529)) (node (node (lf 103914386137229) (lf 8855355985369596788782) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 1130538759554515012) (lf 12819292335) (lf 12819292335)) (lf 1925349) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p24692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fda12cc06f045a376433282e505d2096273bc06f1c751f163fc87c484b309641bac3750791365e24184a8870f08b41c38d969ceb1da44094e738b321522738c22d06f619a412a4e6f8baa120c25d4e6d845a096412b837505b11ace2de86b29c7708b471d482390ea208a711c4110c42388a3d4c7a90811110e2098442884b10442124e6b8c921102734c22d1cd1110e29784429b0308b41bd8d809cd30de46c04e3b8cd238ea431c6850b4514ee34186a88a7314ec29c44b7896e168a38bc87310c61c5a004c00901cd214e39e8e56898721cc42944bf897e164c2614e678c56145438e478b90e21e2a42ec86b10b939961478627093639223f7c8790fde0eaa731c149038e144401e81669cc3072c28985569cbf0f741b24e5d9ca2390272cce59010d396e31786830dda1ab22f7c5ef088139663c287f9103610fe209843e9caf08b46c045278086025a291c5230b12149a418c7710e391e7e0a485110336155c3cf87f91061395671585469ca71104728c0e70f1a205271ec5bb0405201e403887300d238f2727c03d0a220524212819b100a1e76438879c9c9b0afc35d4e4b89061302724c6810d2917ee34085fa843b08746fc4e4785b6369a722c60b0c1a00a229cc5390b45390e32786ba9c83193c2204e3f80ba11021c2c05d1c5d0e061c083850791203638b87718ee22032434c87110d137566ea80869c7b204c6ef4e319c62021a71dc37b04b138e63cb87b49bab37544034e378066151a71ac65f1b5138ce11682589c631e143fc881b1bbd38be20986530a5a110a716c2dd1b4d0aa6154829f079138ae6c188129c4f2064713866e8ecf1d9c4024e298556127c06c4e279072213a2a3c4110c56143c21245458a8a16442a345638ac6389628185429c4714442124e218ca614cc2214e1f8082049c6fa478d90d61e3270ec011001a06da70dc5d1088a14fa6c0c07d1b0138660d385d30a85385e0bc85bb0a4138562738e138b9a17a2708ca111c1f0f2c1e689d4837f010404b801701b106ee0df801903753836115804b047d382e24184bc9c13052c0c24e0789ee35962bb85ea8d67007c05f8d648d5f1acc2ff86ae9c0b179c23885e88fab21843ea40a3898612ec051810485a709e416942478c7e091a701c0f9005138060a581b89bff17f42ff86ca9bfb165425e4dfb8296062a6fcc09f020937de2e885a29beb027c06c415383da054c2d14def82e637ba6f9c5870b1612ea2f6c4150b6616d421c421d8baa08722f5c5ed0b0e17aa6f8c36f10fa1fae43787ea9bdf16ec6a4421f8806087a103c1eb040d37b61fd86ca9bd7173c2f24de9813e035a6f3c5050e2537964098de390e6218a408c22f04fa00a23b3c767102211026f0c01b0c31377e32b8441882611026eec41300d2110a432c85f10c9376e11686650c313766332806f04ad375e03580a09bab21cc3bf4dd39b9a20726e8c81110e21df26e7c27b05d91c3630c87550e1a168a3e0c2230f8208da211c411084510f6209843c9b9b21c44084dcb9b963734677825d19bd3736135826519a5372e66a8cfd04c233a26e4c58f0b4212926e3c06b1b8b01c425e4dc380fa12f26e0c4110c42108a6dfc4830949028613d80a10209037e0a5818681b7036c00780de9b7b132c0904d61880235826ddc5b9085212926dcc1e907de06441094db78cfa13bc3844db583da08726d9c5350eee1eda6d8ca37031b1d7c5294189831200440c6476b8456011431e835d04891da6005876b0ed136be41f87a590de1e923c1cd9b0f0536b611682569b5308b46d44dab845a19ac12b4da986f209626d3c22d0cbe095a6d2c343079120be028818a8edf1dbc41785569b4708b41294af1882a2bc26d0c4150456014c0144af189b210e2433c5b90b45216e438885a8ee31dc44334aef95e22bbc2d147bf8f7e21226cfc8391019367637e83328f7f21cc3df47c38a52155a3bac7750f8502960f880a485b30b6416b83c89b37217c4174d998eba27b26c7c4b1095e0bca3d9cd8f0f65365e334825884b708b412d4d95829606da6a8c5b71aa1364e08182f29b230f841024d8f90f220ea0bec18102e600a20b7c16f02fa00a2102c5bb040936362dc851e843f17540f68103043d35ee0f58d7a9b1708b4335825a9b130f6c20744ed8b6a13b42524d8790121e2643587889af307ac6bc4d8590161e6e42f879a90ab21ac42a4d8390e6201a6c0c66b04b135fe42a886b1011209e43c882690571e5c41e47d190ea1f42414c84310551dde3bb88289afb20ac42187ec9af716f46bcc3db040d1f0640688390f8135561ec8d6e905b201c439882c9aa716f46a945fb8bf635544024d77900e21cc4244d7584f60bba6b9c0cf040d35c61178231079135be13d82b89adb0f946b147798ef21e5409047a98ffa1e5e43a87a88ef71dec3cb415382a608723f1c8750fc535ae28085349ad30cec13d83dd0791359e1ef81771a913596103820307be062a6b1c33906dd35860f681a5043921163b388450bf51f7643087dc8fb321e43ec4d5f829600a26aec1ed043d356e28185209ab31fec6abc8790f651eee42187ba90ef21e443b4d5590e221126a9c1eb01a635461f082069a9f1dec3d74d4d83ce02ac0fd81211a971ea443a8790840b07ac0bc82049a9307ac1024d47890a128a6a2c68b0786168a6a1c4890975) (q (ReplayFast.packedGroup 6 0x25c6708ce7093e070c0ef852d0c76155a16bccdb05ae177c26b42d7800601bc66d86e905ae10ec25f42d790de335204cc09905ae336204cc76919b2336c04c86e90226000c22b85df09ae20844258cd70c4219bc3238e7719cd026604c800300de0b5c4388d2485af117c66e4099800601bc66d8099020e3a6c7328b43168a3364437883708c2115c3358e5719c6070c66f8cd71b5a0d9c32286d50c420afc16b866f1092211c425884d1b06216c4108d9b1c461aec653868103ae338466082ab00be1fdc2688559091a14c406d8ce703fe0e023fbc4cb0c4221244238d830f3a370420f80050a9a066a04cccd501321da4001806f106e336c001806f10de336422b8ce319ae320436a835f9c9e12540594099800601bc437809906be12fa3b4ccd906bf118466f4099800601bc437835f0132017c66c845719c6335c66086450c42075c6538e230ab735dc337409999b6000c037886f06be024c04a806f045a336420b84570cd6338c66b8dad0c8a188415f866f1092211c4258d830f1620847278e2301ce13546408ca701321234014816b01ad0d7e66d86d519c501861fe840e8007326c6698cdb00c23a6c1af855b08ea11b466a8cd719ba018c6ef82c5102a1e3407380031026360c2a387418e9a33922adc55b04ca337a2adc06119a9134e313809b00720a3c05a8d8708450d7e3fb80611b9507ce2498dc0828f3704059ce8d09a901860308c9a813b14440e3855680c3334c04e8d2b08ea337466d822500c2377c40b8d9b1a6a156c40987871b06104c230847506be134c0488133190235cc04d8039092a02cc3b4842103e6051c286818686bf39940208837003201b46608e890bbe15642aa81c70a1a143c653818b06be3392269ccdb1bbe20544108d350ab632e4269848d092a124c6408ce10bb30aac0df455b88ea33746ef88171b36070c2ad81d7198214bc2ec455b8bbe156c2ac850f0a2214b465d8741197935ce6538e21190134d62368cd69a5702743fbc46119b10396310866e813b039404e8cdb0fee334c66c8cdf1bbe37344238d2b19ae1884372866e8fef11ac66e40e59936334c04e854b08ee34ac66f87f719b6039402381071cca025c66c80171bbe38a46e68ce1108e14aa072ccdb0fee0394023854b197233646ef8815102e20846cd84d709a61b742468e8919c23a842aa4cb98bbe336a072c06d106e399466c84131bbe204c40a878d01c918ee28684390c6e18ec65c85131a69039603082251902026c072820b037238040a38d73194d3a8e1d882069d4318dc28684388fef076c3fb4b418c3e19ba3fbc1c30a96336c66c8e891bbe205c6cd85d98bbe1562295c61d0dba19ba04eccd31936117c66e807119b6176404e88371cca337c6408e4f092a202441085df09a5058e1af851c813b076c0ef8cdf00c208940e1841119b614ac0538cc11682329c01e8e230a220524402880b0eca1e6c6cd809d02c514ae66d8cc1190214ac65345d988ae335a295c03d0136125475041639cc6058c2ad855707a616ac0fd85d90a561fdc3d34ea1882205242888765100a108274fcdcd1bbd393e01c8e4e9d3b18ac2124e9b82263352695c64b0cae34aa74cc6c51b593a5e1ed8d489d2b0ff410c4e938802086219ec33d02a93a4611680289d1f16f410147678c921d9a6ecc2dd1bb13a3641088089d17173c10d4e8999b233742978cc09d0f18dc6cb4b7f96fa2dfc2d14e7f8baa086a73dc495084517be2f784229ccb326c0868c809ba7374c26b4d338dd21b646994e4f892a37021b0c3610a39388601a8511092a10826b9c0350ed135362c8859909793516261869090f302dc01448758b9e3572439c5b7040521c625f886f85ba21b63328dac80171e6c005486b880217546ae4861838e393a3cfc1c70f3d094e03c825290bf0f546a648398eae351241bc0411cfd20d60358e7a90071b4c73247f9882638820fcc1e703f1083e0f4820e842b07a410a42378b7a35ca111c223046d07ee0f381fa83fb079c0fe41f583ce07d20fbc1e703ed107e208841e8843104421044278822109a10bc1e9042d084e0f48212842307a4108424d844a09323dec8030f791ec640187b08ee71fe43b947858ff21e1240cc83910311f3643087cc8f2b21843ca47e590de1f923e5c86f0f951fd643a87f48edb21d43b647f790f21fda3f3c8790fcd20ce42f886c904321ac410478790e61e1a3b2c8710ec9161641b85848fef20cc2c247f5906a16121d5c7f707551fce3f983aa8fe31fd41d5476d8fe20eaa005c76d00151d963b2800a8ee71dcc0054e3d83d638f2720c0631c813a162db8dea848f08ac1234dd9845a37626f3c7551bcd377e0348dde9b5301e46d44d5183d635420aac1ef02a91c4e3aa8712850b08bc1424255845a0952100c1eb0401080e0f58202841307ac104424584560912120c22b0481090e11582428873105421c468b8eae1a2a1a3c231068d08fe115823e843707b410d422183da088210cc1ed04310e1e03c83869c6b01e471a4e4780ea391a6c5c07d1b15095e014860b04ad094e11681bb01e2094a741c5030a7d3a060ce80289cff04cc04b42bd81d200a215bc2b707620af273ec58b098120b62a3882d0ab539ee09680969cf31b3c3374e23807a388a6b4c185003e0352421c5870b1612f23d7c3ff1ad10ba63d783ab1086) (ReplayFast.packedGroup 6 0x2b5e2d085970b1e167456b82c715dd1bce0f881ed0de52a1e18283b307860ae42d081ef0776163c0f881ed17a22aac5ea8b79178a0a4425484ab082a00a411682ef1726230c1668adb0de7137c082430587660f0c15c85a103de163c0f8830517a22aac3798b79178a12a454384aa978b2de414881ef03e2232c24c849b178a2ef4543c415005208b45c9846711a7097c53746f387660f0c15c88cc851b2a9c54b8aa3058a0a34461430587660f0c15c8bf11e9a0eec54382ed150e16840f7858f03e23d2c14788c3060a233460d8f4f0052234c37984a91e913d3e2d08597082e235437984bc919b07bc0f888cc9e9b2fc41d983c305722a1c2d0858f096612a47a48f4b954e09741328aa31c562af27a4c1ef03e20a3c4658f47093236845d0825d19b52336121822b0c0600a2465c1ef03e2232c46680289e8f3d1c24c8493155d3d1e55b849b17c93d0e60d846d187330e412e826914d530e65ba826314cd306e60d826b04ca2dd260dcb8304ba2ea25f8c3b307860ae454381ef03e22eb460d802904562fc260dc3b307860ae45438bad1e862fc612e8b84950f16840f7858f03e208b401484150c0612ac7a38ac1150e090c5c24a87882a2fc414588cd092a306c1358c3904d211cc5434f478b1e168420a84ab1e8e0a3446c4f478c0610547a3828f119a126c1218b7a9e8f090c55148c383de07c446188c100513d161468aa29e87180c1214211832608423b7c52d0ede38ba75ac66b00fa3ad27a0c35d04813cfe05881fa9e7b1a6c35086189e7718dc31a851c9e73174c39e81b50a853cde3f587fe8d131d5c34485a29e6b16ac76d4f33835e06cc01447f58b82079c2d587f49e630c3404281249e5f10042e981b51b693cb62d58d229e5710040d282189e53174c0d3821a9e4f174c0d38db49e4b10040d882188ce719cc22484769e47033c104429b8b32164c2a1429785360e8c14b4e738ba239cc2624f2189ba392a691c3d5015607ea637c6b10e0516066378d3104ce348a17ac581091e1462178c2f507720bc278fc5d1034215b42a14f1d82f238f20bbc3df02ed3c6e07a86c5064a0bca78cc5b71acd3c5e06482028cd319a412a4f158a160552789c7d90f9d3c4603a8da29e1f09e412582d09e1b395c25f4f0b891602920bbc17704013c2631c82429e0f1fbc3e782949e0b18e412047df8f761f7a781c0c91af53c061fd8323081d38562db8e149dff13ac0a14efd87520a241a94efb89d61b1407a84c081d7122c075469d8d461a7430c4eed8af2139c2f5408987c2031c100816b02ea3b342c5808900522044776812d01493be606180b9005103ae07580a49def1fac3db4ef58cca0952779c07505e5179627385e49de30f847784d398a0e0552412c25f1a711ec63d8882489fb13f42f54ef18b6e3b32776c0c704023bb415c4eef85723bac1594eed856605d4775c63904893b561ec831b1da93ba628185409dcf113430c4ee584960db2274c4e90bd5384e2748e128acf172c2b385e69dc701d40144ee18b6e15e476fc5cd0bcd1fc619c824b0fe21f741684edd814e08cc1594edb82b607e276cc1831a913b5e1908ed587f6103a769c5b71d2d16b619c87ee83fb0f442d680b102c207f22b7c56f0b66179a768c0f105e53b3e414887e9d9b031c1034ecb809e08fa764c63304813b1e2db8d789d8b090411f85fd001a36b2761c5b7040d36f605780e305fe08546de8ec18f2a1ee2700c1d71c013afe3198ebd808a090a6afc0731abd05360a683469d3b145474e483380ea20ca75dc02f1c413ae631e82409d57013c7554eb78ba6357275ac63f00a61eba1b1c04f0c7a0d8c1224eb38c7e014c21c4eb1868e18041224eaf86ba091225bc0531ae512d625a84b69d5b20843c04eab8c663aa61ad82449d4f18b42114e7b8c5a39ea752c4850d153a7e74f877c9d430a8c73685fd048a090c1ab829d05b20f241bb8da285470a8c1ac823e9b3b0a741e442df85be102c6ce4e9b8c9e017401681171d121102746c0571c823a266e88086855b0d641564e758c7a0912732c5870a853946022806f1ae538ae31982429bef140c6fb4e298b72365a710c5110849361e0eb8096855b0ab411f4d738cbe18cc3d7ce331b5a09143d782429a6b18fc1224d2b8c7e090a692c2a5048533660e38cc1888614bc3b7c76f102d00d60a4809b006a330266bc06d03b6025a660c4131cea110a65ec045047d002e01e84110292002c7314cbb80de025a65cc5d51b69326e035809690e30f7c2de8d48895b1fa41b744a7894e162c256486d8cd603d46d6484d9b7e120c2c384ba857b052c15e8e0090670bac436444380ce110a3fbc70b0a8e1ccc419880a8007000c64d45ef807212542f747698faa1fc22f7c4d5103e20746c18dcd0bdd1d060318e410592394231dc2830c310b5e0aa80288133212433740038132018c66d800300de0b5c73b8cdd19ce11d423581e10ca6337c66b84410c42204c6e68d83108e393c3378c810dd220dc66a45599c4e11022aac5970b4212f226bce2b1c8113462bd8096870301bc43842d78132018c66d843b0006152c16b841d08ee39dc71a8ce71d1238bc2ef88171b361554287874085af0b5c66b846d19bd0b5e2a5809900c6336c21d800300de19b432484770882011c40a88171b9a20846cd88470a5639dc16b81071cca))) (q (ReplayFast.packedGroup 6 0x7bc6d08a7300720f0c1dd846f0e8229fc52c8a9705de38cc1b38bb50e8e2a4a5dac52d170b1fdc3a68a8e94032a2c0f881ef1b420f0c1dd865f0cba196c3268a6b05de013c163875114ba2a4c53b8a730b2e163c2ce8a7f0a7e147c288852d14012b5e5c2898908b62b5a5d6c02d00662aba5c2c1f103de0ecc1e189cf056636844c48b4f00662e144098d830e9a1d4475589e116d52e165b384b116a6193c71f476f8a221dba56bc5a10b2e13124f0ce9d1c6e2c324e7c28d0dee13643574989851a1a0c3778989139e18bc35549dd806200b455149cf92ae2d7a4e3c09b1ca5262614686830dde0ecc1e182b3130f18e426c86a892af2d2c1378a6292a7368423d49278236045455b49258b42165c25d47418136042c3a0490584c22de244ac415082e11f2449c379038239a429f48578a9607bc2c7859d03e22ef40b18b010a3e14440e38895112600a20b1c1ef03d6163c2ce818702c60612401c05d00b601645e08b931cd22c9a3e0c26d1d522de23bac50f0edd1bce5e48417178210545de85970b1e16743a6874717b214745ee853f0a1e14b4482464d83de07c4722453b8dda14ea318c6070d610a361468b4a883b107431886298f82108a255c119092a2492146c28d16c50b161c78e32851b0a341d983c3057216842c782c50c52193414786f3008e12ac048877511aa200c5f28f4702322492401c47304d62fb23bac28f093624941818317138e1b144f0474b8136042c05a46f3851a18a41d983c30572193437985a10b1e1dd420e849b09561d2a3bac8d514e611941358a828e970a34162862907660f0c15c864d0de60a3c2598a59021604ec49246f3851e0ecc1e182b90b42163c2548a7b09320464401464d8b42163c52a8047008a010c25586f3154609ac55e864d08e63d1c3a58a9b155e163c2ce8abb0a3e14444ee464d95362a8c55783b30b1e0efc2ce8ac906ca14943ba4629953e0b1414686290c9a215c13784b315d1215e137885717da014c465c2691705215e08a84d290a3126c211464d8b42163c2548629022a0a3c04083b307860ae43268803828a2492326c49904de305a314c2690c5118c60f589870b1e16740b0815b13ba254c2b9851e8c5318a40408c39051e0a341d983c3057216840f7858f0b3a07c46d0804f0c6612ac7a0852504c62e6457e8bb5093614544ee4629858a196414783b307860ae47198629071e3b22269c49b09a518a632c8e3307660f0c15c85970b3a38d471d8b21171e1d445c085430a6207241ca8956858b0a34009801507660f0c15c85a10b2e0eec2c783bf0b3a20e416282ef0c9a09a413788030c522e243188c3c90070efc2ce8aa3157a18c6319865f1c762142314c58f0b420a342cb859d10720f0c1dd82c505de1934134826f0c6212ac179802b002600541d982b9022a200c42b849b0c51215e14780f51249200e40188cb17d9200e147865f077e167471a8e3b100618cc428c6191e821c4a401c597087616742a48b7b16422e3c24d853313bd18c60098015077e16740298631170519361e183bb058a0bbc2c785970b42167441c828d002600541df864d1006107446a826b150618c632f86311c7618643a687129007193452a828f07660f0c15c83bb058a0bcc5b386d30d020afc2d0858f095629cc401849b10a2216c07a89251c862b02326c3c307760b1417980f5051a0114379858f0b42011c25583b307860ae41dd82c505de2d9c0f585970b3a193446a8aaf04d62fb473b8e3508ea2ff45958be90a8614c44c489df015a249a326c3c307760b1414680450de6163c2d080470956010c369868105de0afc01583b30572165c2ce864d1546200c24d8851124a216c08c86bb19b6193c6c78b7e8c9b1b4c1d9858f077e1674135864d09362af454d874d08ea2b2429083650eeb14541a789ce8c9b189c34081eb130e1a54428885710b2216c6cf87750d76109c11186430c9a0584719837b16392b061e183bb14aa29dc08c8d8f14f5235646a8053008e299a46aca73008a2dea314cbe109623d1a182c1ef03da070c0e28b2106f206da162c2c5060a18a446a4a8780a22bea46aca67187209bc6d6865f170518a618282c5187209a41358dad0cbe2a0a182ca9f0b1e1684146804709560ecc1e182b9058a2d9c37980470da618a45bd849b138e2784163830316ea0c144924629808e09ac12e862909362fb46d38b988c53097431480430da61a0401581eb138e261c34a89e1060621644928775011e0c14111895302b62bf2162cb6703e207bc6d0828d008a00ac1628a5504c62a9c6d6865f04de2af2162c2c51197126c31388c39006215c6cf8422860b36b432f84eb0e050b165398263173236b432f826f17d90a361d983c30572233418283b307860ae40f783bb03e22a1c14686f3058a0bbc11688d900510b1637988cb03de07c446188d5058a31141638bad04af08b412b42c59186232c2d081ef0b2e07c424c82c5152e307c25d82c7082e3a445d042c58b4207bc2cb81f1058a08b4014841709892a5e0f881ed09ca041246ac8c303de07c40f68ac1158a1b4c16382c9154e2a5c11681050052105446a84eb1e8d1bce56b8f4515810a36543830507660f0c15c85a103de0eec2c781f1095212ac20a8029045a0bbc37982c511862b5c1468ac095af0a2c1478b84858b2b5c16482c51761) (q (ReplayFast.packedGroup 6 0x2a4115822d183502a6054828d06be207c5a5428d86be02a45a581ef03e200a41358265051a025c3018420851b0d7c5a581f103de00a413286030c9a02d414683c3076610741598245058a2d1a210c64d16862d1c122838d1c65104e27d8412883b184430184fb09e21ab2209c4f10d510d7e5af8147816a11cc05440b5851a104c05a835f028e1e1c60b41478152104c05a8665051a38cc0a38639008a0e3c122414786be051c5a5435f90da107420980b50cca36b415f8b4b0956046435a80a9045a2074124835f17c2254c3248063138d0d7e0f881ef082608b41af8029169602d441984ab023216842c780a9103a129424a814111010d7e5a5841d0dd20a3420980a9045a207405a8787095604641af842090db2d2c20e8413015208b40f781f1082e00a440fc04504d62d0a210c0450841107614684130b42163c054822d103a129405a878710662d2c25583c303de0ecc0f88bed092a00e42aa84170052011402182b317062c44145862d08391e1e41985a10b2e1e1a255c413016a0a342d08597106612ac55e8787927a12f2255cb4b082602d441980a9045a16840f7859703e212ac022853b8052105c25e44ab84d62a8a05ac7870152104c1168b4b03de07c405a8c17124a105c0148045028f09ac66d40b58152104c11685a103de165c0f880b5008a051a05acb4b0152104c3c380b50b42163c116881d094a0f0c1d983bb056624946d582f3103e108407a84aa88432fb41358b7a828f00a420b84ba816b0a1c182853b045a207421081ef03e202d44368417005200ac40f8119051612545c18d33028d207e551826b15791e1e2d080a90b2e118425d453b956e0a2c66d442188422aba003c495000d104e0548b4b082614ec4928461183514ee3c3853b103d21b62d085970b1e1674559828b16fd207e25c8b528f0f2d2c1e183b308260acc14685a10b2e1e1c3028613098223cc60d478781521e1c40ec1ef03e2105402380288f0f2d2c1e183b308260acc14685a10b2e163c2528c1b1cb6130229dc43b08262d2c4928c1b051a1a0c1d983c308260acc31788f28a67184c358442185162dea209cb5703e207bc6d085a10b1e12940548b4b153e07c40f7822b008a00a46d08b4f0b1e167424a8b4704ca2d7c23a8eab0a3e2d6c57c851111ed0c1602288cc816b10ec49240a9931202a453d886d169616842cb84bb097a098c4198ba081530a345a58957131221b449f85a1078607bc1d9859703e202a424680b5124e104c25d84bd1cb60acc6d08833060a12541318b98860b2acc55386570609104e0f781f113ba36845d6430580ba1104131826910362a9c55187851d5638d40438a9b038a2a7205ac0a9091a2d2c4ab898910da24fc14685a1078607bc1d9859703e2295424a8a731b420acc20940a9851a2d2c4ab898910da24fc31785a103de163c0f880a9060a299c6d084a50a762492003c03909aa17bc40f80070f0e02d2182c86d131216842cb84bb07660f0c11982b316960a344ab898910da24fc31788fa81532d2c4c4895710da24fc0f781f1015209a42108aa281532d2c13480a9005a2d2c4c4892712ae21b449f85a1078607bc1d985970b1e16740f8894105662dfc02e8c39103a08b471a8e3b10362c842a48b8f0f0a14cc04388d113be0c140148a871b91254e5fa895315bd25064c48b4b12ae21b44a0893e92a720cc5cc494183e207bc210cda10ea211e2054cb4b13120a344ab886d127e0a2c054877d1b9a108440ec5a10b2e163c2ce8b7f00ba207471a8e3b16421fe45c748fb8d0623ce37686aa903b377c5ba4421850e16840f785970b1e07c46d084a50827396c25d40a9969626244ab886d127e02a402e805b00b22e7471a8b2e81532d2c145802d1312249c4ab886d127e021c13180a9173a2df471a8eab165e071458340a996960c3c17d826305162624493895710da24fc14681ef03e2104c26a881d1b9a1104321864f015210546d08b7512322e22054cb4b05160a1c4ab898910da24fc14685a10b1e129472d8bf501522e247558b16815300b41e181eb0776071423c80a9131a265c37682ef02b338d459c40a9838607bc0f680a902ba056421088050eca23cc47d855f0dda06e459c493f950607bc0f8826912a62e0a436c95716be2624146886d127b18bc34186ed0b42163c22a84a50d5124661168a9690db07c40f78417127a08b4014802b087626245a585a10786165c1dd858f0b3a11542528e691b56395c3a88e3b05e6150c4368ac1124e24fc6098b31184a14c40e48395123124fe49f8bf50eb22ff249fc5970b3a150c49f8abb185e12544a0493f927e2b346258b3f092a1b6402c81c909aa3ab4043493f927e12543ac8ac4927f24fc2988b3912831b6433e89409583165c2ce85430b42163c2528a5514f629cc5308ac114fe2a4c24a8531127d24f649e8a6b131229ec52a89cf0cba0a3420b8b4b0b420f0c0f783bb0b1e16740f88c39045636847558751094a29cc52e851f14fe12542888a9705de2a2c16389fa952f18bc1df859d0d0618643a687470e2524f64e78989169616840f7858f0b3a07c4493826318722a9c5d08da11d561d442528b990a3e2bf45d284950a22051449e4a018dda1aa24e7c95716962a0c1318ba89313255c5af898916960f0c1d989cf05662b5c52a8a0108b629dc545864f03e2) (ReplayFast.packedGroup 6 0x9041a48f41066625bc029804f0a4600ac006804b04660be401a85970b3a0e1c0988e3b0a86066c0f2800b15ca2b3c5798adf032e38da0f2cb3716562bd459a8b3f1676188475d85110e1620c2005c05700162fa455d8b0d186604240e28dd513c1002e005853118862ff458e86211d76065e6c28e62801707940f581ed0016089c11488cf115222e41ea820d1e0d002e0cb8b1d00162b320cbc0570a4607b41588b1116322c1454d86471c6e143c3fb84110136203c4dc81970ee50ac60058ac9155e38dc385876e8017072402b81090136002c5fc8e610f06021a0cdc5970b3a150c01588d514fe297452a8a6114b22a4c2088e630a22052404d805f0a621e64481876480130024314413189e201d40984009806a0c142768009001a01d4326819b020e04240a38abc83370ccc01a8305070e18d42768c29001201f4602852f170600c40e480591cb100261998035060a0e1c31a84ed170600c461481c900b238ec62182b100121df404340098a62072402c8dcd0f161e741c28c05103e395c15f82db06ce1934004819a856300d418284ed03d6041c158864d0212044455e8c170556127406d438783de165c2ce81ed00f20e1c449413182620ac2276c26d16850cce276803506661d443c343338b42163c4b782a70096014c25283328f0f16842cb830509e224f42cb85a11b860c120a3c1eb03e2051a199c4210d5d0c16199830515051dc6024813c89db1394276476f8ee2399a326cae904da2b5231acb3704da2c82314c03514c5183e15386aa89db00d453186fb09da18e4153824107320cd2276c46f168609b45af433386662ea412f8b828667099c1368b74860b29ac1308a66856307c40f682db0209051e15580d4816b18e4158824280ab07bc0f888e311ca00a201ac03500aa02d4116881d03b607840ef81ef03e2024c32680291c66105c1b38b1f16a62be40338b4f16b614bc3cf40b5828e118405a4147816a00d43a381db03c2077c0e1846d163e2d1c5a98b5b15f22d3c5b780650edd0156035806f00e2015405ac7870a7602445a140558b2e16840a340358b42165c01a80b500aa01ac037807100da2c8c59382650665015605a803503de07b405480410c9a0c142768b1f037206dc1be805489db24146d48b21164e09ac59b430585620c12199cb37028f107426240b5812200d40f781ed163e01b40dc81b706fa0de45a180550a750246022896e80ab165c2ce846108ea14fa01ac0350056011c02280410086015430785ff01220a1c54f8b43169e18b405a8b57092a18a457c858f0b3a0d241a78b6b0e5a1d3c28f4091806a01040484055806a010402a809188421684023858f0082010c05a84a50d5d015601a800d008202a40218045008e165c2c78091028e0ccc1948ed51c0a36b45a1805508ea14ea199c00d008202a40218045008e108419982bf153e13b402a845f08ea11c45a98b5f124e2d5c033864915a204344e3405595f22d3c2c7859d0a3e01545ad845d0a22071c5ab891712e6133c4b844ed95f22d3c5a184210b420ecc2c783bf0b3a13b4354863506ca14945b5834f0a2a15dc4b081c716b5051e01a8041084217f401a80410086011c3548dc9016b11c422e80558b2e16740c785410b1e147c5a9805516b502460488035831e16842c7803512a602d441a8857106e255c2108989094a1aa40f781f1028d26262cb859d08da11ac40e84570a8208b429d800292af07bc0f886110c2600a242bc071016a20d401a85548a772d1c1308b5e816b00d44c6898912a600d40c785970b3a025c05a81270a76241423084750a82058c4ab800304ba215c5e4453b8b4207bc2cb81f1045a14ea4c4c953006a263440e822d131126362d085971b8d241660d8904931311b47a18905979a24145c94953806a16842cb863912de090c1588dc7015100d601a81350272022c054405595f2254c5a7403588ce063c2cb858f0b3a025c238847308ba0154035806f0a82058c28f8957131218e44b78243056200d45f68b11180a254c6144035844a192c1328adb15562f245e08035160126262ce858f0a3e165c0c78541131226344cb8953170209846144997980a09845be498d96f609845f649899622098457d496f854e3c224abc59d0b1e147c2cb818f0a822e945ce8b9915fa254e2978511038e25ba460c63d1d5d227e44f80ab118125062d085971c8e38b4262493f83de07c4116807d005124f643784c0924f16842cb81f103da041417084ba924b16840f5858f03e2036c06a804d0945246607084bc91ef15c423f44f185b601d443784f091e73abc122835b0a4121b62e4821489e316842cb88f6884316842cb84f1084221b437d88f305b623de40f84ba91e721b421086f911ee04b447948fb8cde35dc72748f7884221b437c81f103da23445af8b4714c601ac082831f060a09845a148f394c623465af8267168d21b621084f110d923365ea8263176121b605480770b42165c27184ba8843138c210481f80fa36aa210c42109e313c437686ef0de202a42d08597103e298c6e184aa903f16842cb8dc48f0f2d2c5af8265168d13c637886ed015201d403589ce895712ac5c9826f175112ae1318267179910862d085970981107600d801d0cb22a5a1afc66512310a360548b4b153e042c08a8ad100d6298a0a3c6030c0a00a2054c1471696)))) (q (q (ReplayFast.packedGroup 6 0xfcc39d49058faa1eb2481c4ef0d4a1bfa472cee507520b3a471c2391bd1235603c8dac91a735fc34a48d182e205fc01448cf831e065a0d2c1a506d123362dc87749197021463148b99e6636d2327c5690c9d0cfe19f87128edf1dbc279468b89121a2a369c5b908521b4c28e48a98cfa1bfa449c5bd0411215e05382089007166425d45a185de200c179458f8b1e168449284a89063342c66d826119d51fe66a487f9040d18ee6b8863b0791207618383111395206e0258e2a900701d471947f9809203623fbc2071a9201246fa47c3849632723e0c11719091e7e20a841708ed1e7607182148f3308ec15b478d9ab210223c5c3dd06ae36723c3c01f03791e0e62d8ce90f0301bc6d147758852128a3b9c35707911afe39486be870b16ec1c2476584fe3a9235fc5710d7d1cee2e38214841f038c0c8820e8def10041e446f380963492255c3df09551bae0cc85c704251b4e2cc84a28d870efc121804509011afe21485228d7b1af436086188d770f7c6a446b389c61c1a33fc3dd063e08ec13d82b48cab02bc798464f888a15122bfc6bf0d8618620bbc3f31b7902260bb808882cf00ec0b342f58afe0bd2326c3d11df918d60318e5c8c5f003c35943658b760d921afc48306bd0abe1fe82ae845316fc11441598c8a0562269c50b1e3d08462e382108217042c269462b87a63b6a01bc0371cf518a601e8e20874b0f541d243338b9a0cca307c03f1d4d165e31e8f4089e700f474e44f180da3802276c3e11d9912ae2dd8ed8893f18cc12242ad80960ab224ec0670ff110761fe887485931b4c32782c90d021aea11bc1eb046d0da62ea83688787105c49f43bf80a634aa123c053048d0ece1fe8f26874b16c479f43878b621ea479f43859a92081c04f817c83030604104437d8e6e1cec79e43738b6a13cc2f14371879a0c4420441e58b6207921b4c403020608821b2c1830e5214821afce87094905de0638176836b06d474943338b6a136c2f143059b66084a162c2151d82048a158c5c70326084a157c327081d0a362ea823381e63572114c54d1ad5089e17782f3013e3b8a106c4cd024107060e084c083e316f410341ef89ba365a0f2c0ad03f507066fc80770975065e1b983a506e1059e289834f02cd058e31c82af0485056630e8e78828f16e42418df6826301b40a581d7037900ae0f781f10055039e2148480816b136470540358dee1aa2016c01d1bc100ae115804b005100265b18009005618a4255803500aa02a403e802b0c5200d402a80a9095601d40164035806a2f341368b78806b09bc465402d8c5216842cb84c50d0600ac1df859d095619946d4803504de09a46028ae9166e2e0c02e810f0c7201540548abd003a0034016809b1bb609141ad835d16221c4c0e28e71057e039c3c68781010d00d60158b2717822f34401826d0c922de4220863900aa206c054828d15561e14006802d010e1f040e28b0080571d1c0158055015200343178245006a298c0988bdd04c62ee420e865f071e02d209bc38f073606ea098c67500560154054800d0c5e091401a8a63083a0e3c05a8759119902d61e183bb00ea0bcc12a4055809602d2015c035005601545378a671c6a00d453085970b3a1d443a687470a862a3c54981310dda065a098c03514fe14c42cb858f026e04c453d413788b6119453b8a7300ce1fe401f8e5480ab00d401585a10b2e163c2ce805516f238d459080590ea21d343a3854317022e2c5c781c90a6219f409b845b08ca2dfc3ba8b7a826f2e042cb858f19b604c62f186eb0bbe293202ac26900aa04c41e183bb1ce23bcc71d413180aa2f543ac8bdc80ab197c1168a970ea21bca015cc391726234c5bc400996c60024015805502622d0c12f8b4682630a9c4b7819b00961be435784d91b9101562d08597026207943a38055028e07946058035066604dc61785a10262163c2cb859d15de00ac0b189dd038207240ac41e590de00741af41c180ae2b1462581091d1238ba0b1c62f0cbe25bc153800d058a09020a3c5970d6a04c42d080550262058a09bc1eb03e20aac0a3813708f2013424f80dc82c716842cb86b50989051e0f582ab028e036c026849d08f100ae01a8747152600ac0988163083a065e3ac8a8a82c738b44a085a10b2e015622d84c0805700d419981630056298452e8a7f038e29ac2cb83bb077e16743a3854307122a4c1b4853103c6259a015c03502c62984535833314fe1be41e1859707760efc2ce87470a860e24549865506d214c4513802b00aa107454586b713e6040417b402b806a1d1c549833314fe00ac0288b8514e5058e01a8a6b032e00d41998a7f03de07b43a38eab03b22a4c533865503820d9c0f28a7302c600fc00681b90a522e120f2c1ef03d601441c781848383165c2ce81ed1b2a06ec03d853e832f00d41998a7f0766163c1df859d14ba065c0cd8a670e9a0d9454785210a260d3c50b419b80a625ba0cbc03514e61d3401a833314fe297401e841114d6089437c862f151e18ac2a38805101621943a38a930caa1c2c7338845069e19fc3078a6680170a9c764400996c60ccc01a81ef03da0024119863912de0a9c0278f41001a00ac12083490016234446a8a8314fe297454786211c421444405879b1b3621947318e6714c21c2c549837d036e07040e187c280172d8c0048639054e) (q (ReplayFast.packedGroup 6 0x1f4c3eb87cb0ef609d43728f30970b1b6c370827517323cc256fc03b1436307c4cf89eb146e2b7c516823506720e741e98b84983f0e4c51b4c1b8d6e09e43f84c17819e080a4e8c3cb079a2742609c21f1381302e227807e980b1cd4284853e97fb1c543a94bf98e6a1ce434e48cf85820daa386c93d119e00a2333c6670e1929663db87eb14b12fd613c83d10ed92fc61ed806094b30ce452c4bed8102074a5bac5d116e92fa652089eb0d1e294a5f2c4b31b2d2f8631c86a890b3008400d81048f8b1f1442c4bdd87da16b25ecc3d302b62e043154bd580920612388c7110a160d1a5e8c6c50e012f362c38e7c97930fc459a8731032a37c25e2c01f0022035a5e0c01f01ad039e2b880e6841b0c241064b358b8a2cd25dec70909661c0238bc71710912ee62fe86ca976b0ff41ec840e97631cc46b64bad8326074232ec65d0c311da63b4829293eb0fd41f889f486970d2c1494b1f963e1eaa5bfc70f16fd2ea60248d6885130a241d54ba58096127a5d0c343173b1c846f34b998f961e4a5c9cb3f0b3236ea5c7cb8b1ad91c8e362872297173cdc2044b8987a616bc0b081f88dd70fbc3754b8592f2056c5c081f49707014c69a4b818f561f941a8436f8332171c1b78ef704252dfe008834696fb1f943db4b7b8022006404b4ab78e4a18623dfca0907ea2adc50486990f7e27025bcc04b1ce91c7e010801301ad1c6e71c83a48be71c7c2f9871a8d732dac35c80d896eb111426246858d0a13125b5c017001a0362436c5c907ee084a3c1c3f710d900ee3c1821f00752d6e2018b5a96bf15ec2404b5b951603f4036821880770e3c1cc8a37073625e44e083e9007627ac18883cd145a10246ac8a4c96af1b147904b4f814e2d3a5a9c0e115f9277622285d113b92d3e0ab820896973c341784b478abe140c59fc4291b192cee117822d05dd2ce677b836a966f18e43554b358e621d6a598c6c70d921862597c5030abe16e4214851c965706c40d6802886d3040c1b482ed958a01e41764b27861a0c5c4f44ac5958a0bca3c1c38f0f052b5e6308c5904c2315a3c1c399020e00ec56b839b065e1e0c591c08512f11e0e34c8782922f16f41ef891696431edc58fc7a503a12c5e26084bf09123b9a0c1c7290b76060a37bc6af19fd0cee19d86f6903b207458b89f6954f171c2a78aa68307060c5804b1d8f6e1e940e64b199d82047258bc30705fe276214cc90505310b561fa87d90fce0b52588c4dd1c512c3603981b6960f02140ea4b0584f20a4a580c5611ab52bf62e9822095f702140e64af98926183a57ac3fd1ab92bce2dc84a295df17547904ae98baa3582572c90505252626271898895bf27ac055899e95b71bec6a1451f8b36163428f4ad786060c344e543058b8e0c12564c5af15912b566fc800d1bd1233e0d18e7e904b233c694882518f1233e467826704da347a567c85510952b362d783cf159305740fc4ac58d9238cc1764a9b87ba0d5c54d48cf98d60984638423987ba08e44674ac1802a009c0c34abd8cca1b2a55dc0171b452ade1818317140d2ace05e80a4955f1ca45784aab927a39fa391c4dd0e090cfe28487350e460cfa345c69d0d1618623e1c0e30f852a9e28083049547163435d4a9d8ada151254dc2a107912a5e0ca8ccc952736d40398d5c951f0f740bf80cd04012a2e04b8a8700860802543c041012d2a0e49e821894ff161c2c584c494f701b40db4a77888a29ce2e884ba900717444014a6f810a092c62c4a6b80d6025c0078104843b01ac10e4a678fce1e9a52ec56d0cd11a4e2ea8db50d2635724a0c06d037900ee01d8399146d233e02082b28fb71cbc3ad47bf94a6038c3ce86b712821ee235cc01103791a5e17982ed0cca19fe0378e328077101c01d8db087471f9c3d0403b873600ec189838f12f2021418f8107145a083c4e08c5b03223314139ce1d19ad083e18f827b041d088e351867e841f100c34b403b87360e3c01d40ff8a9e35aa01dca09060e0f9c34c8a2d14ba10241d183a10076083c4e087b901c61f74167403b92f2041c01d87db0fd6233a01dc979010a29843e3827104e61e8436682870692041c16886b901fe188c0ca81cd0076088c3df866e94c31f643f382d10eb20db252eca2d0d3225e450483e7020e1fec6ab87e7041e233e4e380ff81fe293a16ac2d507520b3c16880e10eb2233c11042d586d60db40c787590442038416a4a5983220dba52ac18f1b69273e77a89ce949b17246dc4a279ce23bd46c58da31e2201e473949f3801a368a4f0c0d313bf16f46cb40ff8ba619f42b484e3088a11fc23b8047012e01b407f89dd9a9a1502334c6691b16368c03c8544939f362c78884be938f0654398819693730b3c4b8c3a906d5083e4bc8a091382083c516469992e228b234bc6c51b2517c634c85f10d2d265e33e8708931b1cbc35a875a931319f423f4693833a24f215bc6a5056d0a0e141868a8987130c3494803900615024b9c3cf03c925c61258a0890af215c092444b80d601cc0f14169888a12fa0b2c44b0a8900160b4800502c9259e2ea86c502063c824b0c1a706d1255e3ab827f07911e762e4879c92a7068c74049418fba0b52449c0d311251de63bc87b8927f0cbc382493d81fe380a493c1990b8e10246ac821291cb1f9c3ec824b11c924961f98214922f05fc791473b81c6) (ReplayFast.packedGroup 6 0x2efc56e80631cd6204c40c8d83109e19bc36d8bd300aa18e43548aad091a35b26e2cb37157a2b645d780630db6156255ec75705ba2af26e1cb3708e230b26deca89166e29c26c2c6210c3a36126d9c04f1d5136ae3a28b609b3f2cdc5b24d978ab6108a3a2c4e50e8a18cc3ab8755045619d430c8015093e221c042839b11351d163198745006b136401a474588e61d14544480d878a0ed46cb474594ea189c3a68a9114ea18cc3ab87550b1a166c115880d152a196c3a286190a3a2a042878908901b2a4453a870b101a3aac52f480d952213cc28a880c806b1d5c01a4d9d8b3e163425280550945365e09a81390571364e6bb822b0c7e36363938d1f9756098c5e744a98b3e16340cd8d1f095136165f98b37177d35fe536826514e135de11586330cb907ce01981f28e4f1d5c3aa84170e4d35b601c8dc08cbb1d5c3aa84170cb935ae02582a51ad304a46fa4b378df62cda6b0c4170ccd2cde3ab82a7166d356e39c853e9ab31d5c3aa822b082a18fc30c4d3d8c4a143c249841e9a6b188430f8bfa9a672534347894288830f6c10040018926189c2208001084534be1ad8e0c9a572b5c136826719a51dc602187709a53057458f8ac89a4f0f64194840e9a4b173c1fe8db49a4306445908db890cf120c4334b7986ba2de268fc2a5077d206e152881a8caf195c6ee48c3893600e44614c638522318a42cc3db10b133fe2dc851c905b143c4164cfd83ee20ac2f047c787fa1f1a64fc5b30aba356a431cf3b0d521d5c4314c7f8c5638e41584c33846a336a317c1eb0c5d2cee1e78c7e842f0fbc10b42af87b20aba551c3d31e690a0e36382828fe30fb43f842279676089a15ec073057921862088860870f0f541c3417b83d60d6c551817a93e30fc44f84be987aa2fa43da4c2f985e30ca64ec3d503f531fe1ea89da98f70fa4158492581c62492260c5950b3e130263cc5d10a8113162c884c498ef005c00680d48e4f19ac30c46419466153451a423b8e4e08ec320468b8c3209fc3454c7387aa07e2638c21f065d31b677a8f251b59007e00f801101b1238e1ee82b511c60ae2635c57b08fd3146412817b179e29c41338b94989716542cf84ba988b316c67e826719d10cee0f6833a988718e43584c3d99f633b41328d109873169c5194a0787aa0c2c1c347c1940e1f02619cd271a6e097c63b4c2f985e31cc12e8c6c985f09a41318d20818b031401445338c0a14ca614c6391d7918c62fe8630984b16ac2d48998983f16a44a14c1b801e00340824c178b56169c4cd4be98f2e07ea5ccc79707492e3e68886491a0d2e1667d8ced04ba337259cc3cf079a262a3b9c7731672322c0848c5c967304340888c4c956f1ecc1094773993e31fc08b8c5082f70d643b9416d82f605b449e4a2b94562adc130826d18e52ade63682671a4128ae6978c7b04be34f2503ca071916045462e4a078232046c62647c199f21f0462d49c588ee18dc35849238b5226da490c921124524b62d48a309247248c4e2830d12592486189892093c31a9426e89e083e303240f849f587da3b924dfc5a90b4e28f24dac58902a913162cc84c492430c0418589208f0f005c3c3492386060bec49149ad8b121c4a4d3cb891c721baa4d1c0f31e55085e2e38199042d25263908ab6861f100414642d185f60b4213aca1b170a0f6c0c682751732252a13ac39304ea2e141ed8b7f04663c0c76b89f51292268c18789a6929328240f48a2d129227aa4d3c9a3134e26b44da823507a22e3c13c868f167125261f8830f07a2306a13acb8507b606344a482331e0626fc76b81e907ee281c1c98a2b067209d45ccc0c7064e08046c483b9056627a615c804f1dd509d613a89e907a20bec13c8be91e0d2e165c28a1a971f0c3c35b8f0e85a309e41684b85933e0e741c98b7f046628b44bc877b13812df61df8f051c1a129a59ccf1305291dee19c815b16fa2ce412f877a970305845c08b8896fb0ce41e9815b149a2df41a84b3987ee064459c42338baa0ff41194b39967229325bfc18d12952cd619c8bf4964f3834765820094b30fbc52c48598b76081a42bc85910ae1862586c89316192c8e066838382ea08020a8c38302a12c761f28b8e95f7255c5bf824495bf2dec4a048b9808a025a449c01f0032041242bc02d004604120a8c1510e1f1c3c1a347d786720dbe1f7836e8fa716f40ba8c168f8f174c45c436987c2224a0c6c03b031a286a0c0c5bb07c203340c0431787fa32e20c6ca53031a36c216ac3f1166906360c683d905aa0e4c1b48bf1138228b418b839d12f22c8c526877b0f72055c0af87951126292452085bb099a215a16ac39d05a91efe07182c485ab063418d82f906d228244bc8b230d6e0e4c51687bf0d320ce41fe8bc91aa6293c52085d3099a357416a80e10f1e048a3cec3f50f390da60c6899f0fa60e4c1ce8a2d062e0f644bc8b2302b61dec4e083fd0f8e09ec1b447c782b628b41f8833907a6079c50486990d6e1fc45e48277149e174c16a87a70f8e07d476e82708fa7267c18b818d063628241c986b70f7e28b434c83fd06720e744bc815b1792293c2e98db505aa063c3d08afa8f97174c7124275846a27a20c6c18d0076286c56f8a531b622c9c13a89ea8ef70fc42e481910dc909d61ce8979164608d413a80a7015e35ec52046e5963a084a13acb85052e))) (q (ReplayFast.packedGroup 6 0x2d2211ecd8f103d05ee016822b1b3a30046bb8c1902f6307431c88510e4e2f1c1328ba282f700b46008d77183204bc611817b050e2f9c310823d1746395c03e8e6906ce0dec5998c270e16191c16b8c2110de2f1c36f866f108e21a43998531182a117c1378a7c85af1884261423d805a30046bb8c19025e308c0bd828717ce18842cb85fd047a0b5c3298c2109871a04367815909862122329cd771832188432988491b0618a455c82a504ca2f1a329c64b0eae19bc36686df04ce1b2c5e38a7d063a01c42fdc1df012d0b5e2cb823d0bfa35dc60c864b0c42105c3ab83c50b3e0f042cd822b161613cc6c188490cde056436686df1842099c3658bc714fa12e418e82a500e2029466b82d68b2f35dc60c864b044a188420884170eae167c3aa83c70b2a163411586671b6618646138b0b0cc61c2c27985fb184104be3aa863d06c61d3c097417b805a30046bb8c191b3a05ec55c86db183a194c2cb8c228db71d5c621465397ce188424d86291b0621243298749184e191c56346538e2a2f9c2c6859b182a17de28e81dd8a1e28f20bdc02d180235dc60c8be700aa012c7068c1d04860d2431e8c2306b62c2c36d80998c4213cc3b78d830bee026202ec8d30c5100b632981dd00ba367421d87570b3e1d542ca822b156205ec3198659005a186400a8245101a19f436584bd01ea20cc170881717a62ebc1318a890736025a40bc4930dc223f2406c757140105ee0ee817b092612544068c3b00aa2afa406c80d156207740bd8495102d203655881dd02f6124c24a880d0d9a01746ce885118762b0c3798d6b0c7a2bb44c3879e901b01746ce843b0b3e165428f8c3b15862c4c40b417b9562077402e8d9d02f6147c4068c3b11722f3c3718a429173147c61d8627157a2eac56e8d6b162a2afa406c05d0876203423b847b008a2b84035812d09a1203602e8d9d02f6147c55881dd08761274419880d1c9e20144048dcd1042238c6ef84d50dba2eba0bdcab100ba367457b817b00aa214455f8919101a2a6240bc05d0876167c2ca84bd101b017421d88330ece205c5ca826f101a29b240bc05d0876099c1328a71101b01ac093880d11711d9e5568265155105ee57b8ab100ba367421d859f0b2a1c243b38b25123205ec6b58aa904ce205c52b417b878a0ef456c8a9904ce0a9452d8e0d026605ec06d49198876167c2ca8918964b10ec2cf8595157e2c4e02582a51ad212f257bc6cd1562077402e843b0b3e1654589876715ee30ec5d58627162b201c3144af795ee0772589c1dd0d9a17bc558805d1b3a18e44288af7179e2c4c575883317552c4e0ee805d1b3a16342cd8263150a1dac6d98c410a4a2c4c28a8a3c95ef192431088fa91c704645a645ef80c604342f7451f8eae2f820eec05d1b3a10ec3ab81dd17de18cc471851f17e5238e0ee8bef00ba2f9c21d87570b3e165447186cd0da21b8c5fb8bbf15cf196436582e10979238e4718ab18876017462548e395c21a340ee8bef0c6601745f38d9d0eae0f143aa83b50456196430c80150486238c55882b909321bd447e48e383ba2fbc319822b0eaa1d5c32c8619002a09141218833173600b402e8d9d078a16343798bbf04c629d409388b91ace238a570c05d15bb10ec24ec59f1bf9077602e8be71b3a19240ee8ae10f3e2064427849d177e21442958bf290a31d5c31c82a70d61127613786e914ea1dac69a866e83bb192402e8be710a22efc13782650dd229d45cd804500d61dac71d8d3517fe19bc4238dcd087a1274294852d165a2fac0ee8cd704a70de412948518cda017421d881714ea099c5cd88331895205e0228835101b078423b479f80c639aa3b3c83309791d1632c8c4a8ddb376c62546e7876a16341ad81df0ab2062409982068ca701745ac46298072214228fc6a90dda312a000c849108e360c6e68000813b19f43cf405d80ba152c3a2843b013a11f2097c35d0a3e1cb204ec76b0e8a2d8402e854b0b36163428e8045078a0ef43248d35013a2fec3148443167a04bc66b8bb7027209945ed46299026360c3148b1b1b660d6c2ac8639101a3b2a04ecd350c9201742a5859b0b1a147421d85950ca6063c29784430a822064427866f013a1b9c5df850f148d027669a864900ba110c40c884f0cde205c6cd852f0a96166c2c6851d166e04e42ac86db17e6027458a46538ca601742a5859b0b1a1474022805d15ba2b9c592806904ca2ca409c855915ee1d9c7114ae7808a139466b4add965a2e6c66b826502722efa562c52d1775194e02e854b1cee1d143a9412f80de335c1bc812f02722b143c0405d80ba194c5b84ac78db619ba329c7490ca5261e69a86491c4d194e02e8745087630ac61b86490ca51c5e40384f28ca71d0c61a859b0b1a14745f58c2b0c42194c58784f31b06212433786db0dce30b459b8bca8ca736cc1ad8ecb0c7211f44068559808a0d6c0ef8b7b031512ce310870b0e2e19ba02ec4e31b561d64329875700ba30c45fb86210966311c02a8639166e1aa45638bd7091a00e43738d968967188432986db0cde211c6e684711c7e2a3202ec6530966017440c884f130e2b74373866f0c3a156256ec4b300ba261c40c884f0ca6361456e866f04ce1b6c6de8dc317a50176735805d00c62b9c2388a5a8ab32bb45f980630c4215624c3c757130d2b763ab8d851b8a) (q (ReplayFast.packedGroup 6 0x111c23f40b3805a18fc029858d0b3623ca04ccdb30a4100e604084c7005a11a42298039095223dc7594039805a356401c866508d22e0c02e802d1ab200e433284691a3d017604083c5078e0ef41378c50807300b42298035898e312a016c035098e026402e881f00fa0d8c115809900ba1c9c30d80391aee00b401a812f17de2f3c01984930846046c37180b2825f08ac04c805d0e4e186c72b8039005a00d436e8b5103e6360c424826f06f62f7c323866e80bb00b404c8d7700ba347c1338b4880bb00e404c8d77005a00d402e8bef0066189c24984231012208409786e109a904be04c8d77005a00d42638d9d0222045c5758d6b157d0176016805d04ce2e6a02ec035007200b42638d9d092607cc6c1884904ce04bc295864717761d240ee4039813235dc016805d187600e41338bae8073017404c8225188e01f44378038844b00e402e8035013208945d7881f0d6a131c147422580ba02646bb8c3b04ce00b202ec05d013235dc01a84c71b3a08ac02a863910a21c9c11284950ece2afa112c22b013218e43938035098e36744288d77044a2fba02ec035098e367402e8bf310a200e202ec0991aee00b401a84c71b3a08ac02e8c3b0c7221446c6415984c62eaa02ec02d0066020404c8d77006a131c24086211b82360c4248099005a00d42638d9d0072099c4288baf0e9201f44378d19188e191c36a866e807300e404c8d77005a08ac5e78bd304ce18e43938b94807302646bb8417005a00d42638d9d0eaa08ac137826318762eac28f86db0cd61a72016c035098e3674016822b007218cc6bb8be300ba0564604849318961d5c3aa86590c3219f447e4159806a131c6ce867d0a3d017601680391aee01745e18035098e367436686e30a3e302202ec039005a35dc53c8ebf050e2f8c3198035098e36743ab859f0b2a08ac42886f318122ad431384930c52202442a805d0d9a1b445738c0c80bb1d5c3aa8e49181a196437a88fd0c3100e60168b550072056402e423d84ca29b20acc15916ca105c01a84c71b3a1d5c3aa822b0c72214439386190cc608f20acc035098e3674115815917e618e44288727044b2efc1328b9a82b3191401a86d50c4219bc4248d831c9e131c6ce822b16ca015431c88510e4e1d9a02ec039082e00d42638d9d0eae0f143aa83bd0b1a166c1158c3b17de2a1402a863910a22afc3938619179e12545d58663023230fc17782c7125e117c2248095185627f44ae854f025e14744fd403980ba05645b08b51006a01c42638039103e117c112836390de0a3e16d84c0844b00e4112822b0e4e18f45b64225845600e4393863d0b36163428e803509261b7434684c71b3a0a3c381822518610a3e147850f16b90a3e40f86c5147500e601a84930dba1a3420b84c71b3a1d5c3aa858d0b3608ac01c823d0cc6186431e828f176e117c5d3851d0a1e1c2451d428f8c9609945ed817b08be2f2a0bdc17b1a7908f65d9826517ad00e65b4803509261b7430e8039169107765db858d0b3614740ee8ba68073192c11587550eae105c33186190c7a365c01e803908be156c20f850d047a143c5658b1b0266156211ec6e7161d056602e8417006a1d5c3aa822b150a2a3453a861d0dba198c24986190c7a2a440ac8a57047a14ac424884b1bc620846a285f9051e29b41328a71054a38341a48718851f01f4437883314e2296c08984d4847b2a14325864714da360454a415989261b7430e8e4f1012360c42a88490cde17d4325869514da0a3c03e886f14e1017601a805d150a29d4322815914e208f452b817b1c9d08f601a86b5098e36746b584c082b300d402e8a7509261b4435a868d098e367417c8703148501765a8805d02b200d20bdcd8302f50566249861d0da21a040ac8d45109105ee424852a80bb011401a86d10d021a345f78627092605ec5e7823d04861bcc143805d157d08f631e845f188200d45f78493098e36742c6859b0bee30aa0bdcbef0d6a00d42638d9d0b1a166c17c870308be30ac0bd863d18821474112c50f147505ee01a84c71b3a0be435a83bd04561c9c3618bab1aea0b1c4ff4035847a05ec01a802d0eae1d542c6859b04560d8c5f18c070822189c3198eab025e2c242928c0f09e61454402822512121862112c6430cb2196c32f8c0d18222e7c340870b044a21121b1cd7716c208f611e836302f511660368d8686c700b45aa84af16d108f60bd823d01320d8c32280350d9e1a0430e84591092211c6c1885b169a04bc2cb84c314ea2a4431484f314ae12cc52f45979c9a207a261c12f1b0600d430e826717362edc31484f315522bfc259c2a51a5d116601a861d0cdd0d8e01a861d005a11745f18bc308e2300c0ac88491b06378c3148e23156a2c2415283631c1a303c1a4850f0be508f60bd809908ba08f41378a74847b05ec04c80350d9e1874461826f14ae2de45488645047a143c2598a9504ca3604536423d88b22a0204cc02d16a900d6016823d17c6302431c8b37178600d460384c314f2011412283490b2e303436b876b06b6303c04c8b088b2f130c53c8c29050e015455a8039006a301c59b8bc30dde147c2468dc110121e243a58ae3106609945cf44c3806a301c59b82d784de2f0a01ac639006908f61158d77047a30ec31c8b370e4e2f3c5d5826308ba2a1211ecd9f078a0ef411e8b4d04ca) (ReplayFast.packedGroup 6 0x98c677431d84de099462c401586ee24443b0801484b709ec18e82f28373100c76841058ba60dea00ac01511e1008e2c685950bd1005600a83c6803b0ff46934015873a00543018399048a00740dc80970c16008c1948393020a096c33e84a9104906e601183290372095a1b1c0c70565095e27d8418820b008c1c981b90c160fec13d85a0813b055c0fc4023820a008c1ce809d098e0ddc488889b110e22bc46c85ab1a4602ac095c7ad0f2a3cc2013c3d51591008e1b183db013a008c27282568047008c1ce809d004e00540958441026b0e640c54023813a008c2dd8d79026a105420d85710a3a1d3444a402386c616ec1ed80230ff10f061fb82b086c7136404e42578372105c0118a7f0ff10416272809d873a236404e81b9082e10544268257013a0f040dc8417013a12fc737801d004604141b183230372106633e87068783105c0dc84bf01c2106453b8e6f082a029c1bb89111e06049c23d889b0cfa242c45d88ab042216ac5f44257813a1b3412b4363813a095e30886030832105425181b9082e37ca04ec6110c06095c356809d0b2d095e0dc86110c061ac445440dd8c4e230a04ec417082a06e425f8df3013a35e470f847b0cfa0f1a04ec015004603741e38363013a0cb412b847502890d8e20b81b9097e106425d85d506ee2444308860b0c0618542298857064619f412bc1b90c22180c637409d882a105c23c84771d7e0ddc4888257013a114a12bc1b90832105c25f8a77082a11e41bb8911004e007400a802301ea04b412b8b850bea0d8a095c015004604ac06c41b9837224441bbc577084d06e62fb83c70372105c00e8015082a027433e84d108f506e630e81b90be2182c013801d073a36245f888bf11360e4c1fd88e904b606dc46e81910496330a0dcc3c70bee0ddc0dc88ae86ef15c404e41b98bee0f1c3b081b9073a2b0430e839d078e182c00e867d11363a641bb815d12110dde6558cb304ca32a20dcc027003a229404e8377116e15ec2b48571111a2b040dc88ed078223aa30ec3c7065a17c22fcc78d18f511262a984488bef138c1e344a98952221a1bdc0f106f517d62a5809c8be31d8447843c182ba0f022cbcd0d122a2364347890089471aac25143c78b2e15dc1e343c5805a0f141da831b0569165e21383c6883f0c6c20f445388a6220c26588fc88a71324229452d8b5614b22acc25f19b514c60af8d208a5b17844158aa28a571ecc2f0452587e631fa290c23506722f6228fc3f30f7d146e11a8c688a1b00b43d744d5818e0502267c3e70811130e5c487b10a3513060978cb0896716f40648208895f16f478b44a986062372231c32d081d114e26788808893057467e442789c217aa212c31b1aa9108e1fe8eb6883f0fec6e744118b6e179a1e3c9150eba24421e1c56d1c310f060c98ca486f7100c6ae4377882e10642ea80f309790dd61eb840e86c70d8c47c88fd0aa2133c448809511010d8e26484cb1216220c2a88095112d0bbe28a842685af0ddc1ba42c7826a2a1a147c6830d0e0bca11eccdd19f609a462f422587b63c020f9c5cf0bcd07761ed83848337189c314416d9996177c664415982b2331c2988d0882b314bc2968ccc825f04bc656850f196904be28985111a0502ce4038af881331a0c5dc86a880d300fc212403580a600b41e18eb4805b00d45ac802d170601a431f8053155d01a601680690c7e36cc2c6859b0a42014c578406980d200d45ac406988c600b201cc61d0cde2b3c2f84035805a00e4235803480bb112429f4035806a00e4016863f0b1a166c3b58098806b00e4263802d0c7e10543ab875508ae1bb4263802d0072115c62584c7005a3acc254803908d6017401a8bcb04ca2e9a01ac02d0c7e131c75984a900ba00d40598db3025d00d62ca802d0072115c235859b1ab2198429f84c71d6612a402e80350c862e0c1a483bf0ed601a2059c02d0072131c75984a900ba144c3b580b2825f2c0c1328afe81672f6c1328bb680d301a46248bdb0d4a02ca034c61f025e1ba4059866f0d4a211c6048baf1a3237340348e2e825f2f0c5ca8bdf00d21c2c7178de50e3902ce3748a4504ca2b145cf405d807200b42368b60807300d40168039016601740978d771b26066c61d412f805a35646048c070336197c5e18263173d0176059802d007200d402e8c0903360b5a02ec4c7005a04bc0168b83016608ac31f87270cda0172059c02d007200d431f822b151229e40cd8d7702d900e6059843b098e1d5c01684150eaa18fc3768035005a356401c81dd02b22f4c5e780550cb22ab45eb8e9b1d562c0c0e58469179505660168d59007207740f9865902b107ce01a802d04c62eac5d78bb300aa2aa474d8eab15fe072c2348ba683bb10ec2638745150900e6336802d170601746bf4035898e00b46ac863f0b3e165411580390166077401a8a8514e205b425d8665047905b65388a850e4e08f201ac02d077e1a341e283b501660ae4263803503e600b46ac8b8300a610542cf85950782166c11584bd0d9201ac093809f020a025c6d0816d12a6055201ac03503e7115c01641dd805a131c6ac8d770e8902ce01684c709523acc2b880b2825f12a47598453016500e601c8081098e00b46ac812f03e6364c0ee847e83e700e401684c7095202cc75941dd8cb200d2097c66d00720204263802d1ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec66b81c303be33346608511196d178e324826119ce0114048876b19ae346468e8ccd0a1e110c6608813038e360c65b819b06b632441528cbc8b8f117468785c719e6192c1308ce701221dac68c817b1a39171e03886211bb2346c36a864511f619bc6488849106e360c71181df196d16ce039807702b1141628288668b5f0c7c6b745a1843608642c38642837b004400681bc8b1f1d844b545659706129a260c3ed09810f8e2dc83e2894b16f4252455f805a3ad20fbc5af03ed0bbe01e82ee895320cc25441778b8605da25bc02d096d15760168d72856f0cac15b4459808611622acc5d30d3914be0168e5089fb1a7c3b244f987e2298227bc7870d71136e2e885a089830c0447244a98cca31b2228c5970c39109e1e58b1c884300b454d43f9805a1e2a1b9c02d1d410d8e281855f0d150c562e88b56856f032c15b42e987c20d8a14bc291052e08b467883fb07f2236c12588e68037006c47742978522184c3068dec85230a44477423187d2249a0f2c8a30156231a0c3c3d303c90276222865a804b0f3c2d881f88037006c2b28025115a0f3c06c838f11ce0f9404e8409062a0c4c48984fd1109027606c84271132006c29488ad079e1fec3fe8d570f2e0ba42d98729052e18cc04e84511bd622f2012c0d9071e1d0c47383e50522109c00d85cb115a004c0128373046210840c384a885d3241c5668898846316cc27b82e8845f08bc1188b6716d20f22254c2310456397a0b0c50102c1006e00d84278736036200dc0d90c1a185c00d838f0e7d006e06c802500360e3c0de88e7121a22643988a968843235c50388fe881b170c6dc42e98b9615742f1409d91ce22b44868db9193e15f404e41fd85d207f21f1c4ef0ee90e4646b89130d1e23fa1c6c5b509b50cce27c8d64830b15dc19986130c0a08bc115871f0d520aea06cc5771dbe181400985ed0b6616dc012838d0026061430286170e5a0e4448380d909810e4644c838d8af2109a1b7cd2b15ae33bc12f8cde85ef17342b742918ebe244a126c73106dd04be3988d6281b305740af88a08107171c0c9866680cb041c04183670726232418980650a5e22c417b888b010a1b9a041c12f020e08b4115836701062a846408c83153e0c34032826104be1bbc19a8c8d189a118423684730df232246438c8b0166323a041c107002600841c980d9091a0a4400d822b06ce0c340328335071a020c1c88c56810708ac1168cd30d9a020c1338cdf0df21bd43a68ce119c6339431286510d0209343e28690871b041c009802101aa0e341ef823511c10e461ca8836871b041c009802101aa0e4c06c85bd03d61834302822d0036185c118822b06ce35241868065065e0ffc2548b451692097c53281df106d0a461c98107057e0bfc1b3832f00c904be083836711ae0c3403288d7015602bc0538107045a08ac206838d07220cbc19a83ff025e1c0c08b83e30dfa1bec6958d150522337a1f1c22d04561564675412f820e08bc118822b03be078409784ef1d1e0f8c450823508422d141e444218842163a097c6050026185c11588a711be3c7411a872d11ea10e40978cdc87c73a3c1f1440d815e041c009801b012e1c2c1fc840d0dc602145328a631ae11b8e05386e31af6223a385c1070026006c04b80af045a08ac19a8703022e021444784ef0cfa20c2381c22d04562b5c62b86f918c51bbe1fc86ed881a35c2373c22d0456004c00d809715ae0cd437a874718ca1d6463342f785f2041c116822f071a0e44462832f066a23241ff83e9079610243fd8d570d8a0bdc07087828a5f10041ca81ed020e004c00d8097111602145328d71081a31c2032c22d19d208ac66a822d1b96004c00d825f18b6335c23a809708c211b46628cfb03be33dc67a80650a5e32ac31688608dc72224055888a8dc334cc49540d7802e003406b40b58ba2111405a46c3802e003436146db81e639fa368c40301e20862361c5cf0c0603b410d44db8b9a136c2f4469587b616dc76186951a911af62ea86ad9aba2a4c1c2469d8a1606bc2a146959a4a194c20e46938b86249214cc0ab05323cb2345c44518f11a1e13d80bd01f63c2a333c3e909872c8410941618b5e0584261466383262a9a330c3790f010236049808d00510aae35486ab055636fa32dcd4d1c3519662ef8cdc83571cf40d58a9c81cb19240724653813e012400a46479aba190e1d6820680d318b428880688c7b1a0c33183c68223343c650811118cd18ee08e8d4b03f5129621680cf094918d62bb8e848c67172c74146298b862adc2f042dd8cca0b7416b8254802b00546af41dd802a077230fc0150f8d187600a868a8c3300544684615802a2522308c0151655182e00a870c8c0700544a945f7802a2fe22fac015155517c600a8b308b43005458b4597802a1af22bfc0151505147600a869289a3005449e44a9802a18ea1c2c0150709089e00a822686fb00541be44a3802a1a7223cc0150afd114e00a8f3282df00540b7441b802a3cf20bec01502f9105e00a8ef88113005404442bd802a0af220ac01510210f1e00a861880530054014437b9ba61e7a0a9c02d1689053e0a78153075a352214bc5030aba14720fbc15d03ed026e04d8634818b08d414b40bb802a02ec0624377802a030443c40a9802a1dc401480b7030900ae00a802b01510c76622831d18c2) (q (ReplayFast.packedGroup 6 0x181c14282d71b45002e00280351a2d001e0bd8d12800b001c679800b19ce0974680800518ce00cc65b81df005e341423984611a1e34246ef88130166360c68c860f006e123464881330bb100ce0058ce7005e34143a88d1300d2202c43285110e9a34741a785f28063135c68d400b800a319c2308d09000e33cc0178d051d561dac65b87171a39001600580051a01002e003866c800b001c67980051d56097c6734005800e33cc2f1802f1a0a001468c8627196e3aec4028dcd00b6097c673881b192200cc0e5880f0f0a021c0848ca1022e00c468740058bc6152c0038cf300b600bc682803304be098c6738d011d56015437c800b054e32dc648834906ba14440e58d1d0a4613cc405880f0f361e1400280870156041c4aa8397066900c62588ddf1a11001e01e8ce70072001c6338031196e38d401f87510e9a33344058d131a3a05243cd8166807b00f40038c6716de01446808115021e3244650804b00ea1572028c03d000e319c723881b19420424648403d800e319c71a8ccd00b200bc6828039006232dc01e80870efe360c27980508073001c6338031196e071471a8ccc800f00bc6828031196e00f45b7852f00de339c6d382bf007232440038ca108e6343c08680531a02376468d846101363422029cca11922343c0178d05092a0a2c3a58789101200da003c03919222dbc2978ce71c8e20cc6808d1b01ca0a2c0178d0502321b640038056807300bc6828b6f0a5e339c316806f1b4e197c33f83ff06ce00c465b804100a6391c41982e3024e089c23080971a1211d40cf8d13199a019c01c4053994238d4029805788c23422029cccd00be00bc6828b6f0a5e339c316865f0cfe0d9c0188cb7087600e423a8d128073056443040318cbe08b40178b6f16e200e429480530062319c23a806f0cfe010c2308d131b4e0ffc0ac814b03ae1164278837f00520af46ae82810b22161c2c983c9014a07fc054836101bd00c602b803100a700e4237845b096e344a01cc03900a611cc6334053805e341471a8ccd007e202c6cd87510e9a344c68e81c90a1e155a01fc02f1a0a1d443a68d131c6e347201cc02f1a0a3aac673803f1c6a333401c8c6708ea344c2308d0900ce10fc4098d830a8e01463a68d1c80733aac67380319a1e00bc682803f1c6a33343a8874d1a26177c68e81c9105900be0188c67005e11b468b402f8062319c2338053005e00e4673826b1a0201441c08cf280a300e4164402f8072339c0188c6704d63404017805100d604b42fd40538062115c6334031805e014c68b803100af3aac673403180a6345c30e803100a6345c2348d13010209a412f8d0119e6391c71a8ca108ca333408881c907f2015a029c053007300e4017405384da339a01cc63f1b6500d632481131a1100be01c80351a0232dc5b78b7100c633cc2358c6700fe00bc67380530c7e0a8c2af83730de6090c684807500f2324414e8ca1199a0b7408481c508a901fe01c846b18ce01fc1368d16859309846734063807201fc68b826708d6319a01cc07f1a2e2dbc01c8c6700c634241648ce70abe099c67942c980fe345c01c825384da319a089c64b0c8a33cc68d807d10dd018e03f8d170c9232dc689803918ce00d46808b6f04da339c02988c11a3a144c66c8267199a33cc03c83728073344c01c8ce708ae342403f8d170c92188c01a8d0100c62064427866f04c233cc6ec8d1b0daa0b7a031c07f1a2e192402380351a02110c6668cd7025a1e7c65040398c4a00d468080911a3218fc3798c9100c6011c121828700fe345c2338d0f0dba192401c406389320b7a01ac07f1a2e018c67381130592342432480350a52119c68786e90b6610f201ac11308d60b24089806319ce014c01a8ca100fe119c6878d170dd23424689864904a6333422185b39032213c5a0876b1a39094e68b8cd703b6094c2d942c988ae044e0898c6680c701fc1358d16806b01fc68b803504d6339a01ac63f00a601fc68b8b6f0226319c319806f006a1434684866500c6346c7358741102a324442e805505923462319c07f1a2e16ce1328cf285bf119c687411380fe09bc68b407f8c3a196c16f8ca100c601fc6808cb7022610ec236846918ce344c0178263039633cc043877d1b9a10fc25bce3502b101fe234807e88ab3a3468d407f80fe11b4633407f9a260b7c65b802f039601fc2328ca10102044430e805780ae021c3be8dcd1bbe3a346798e2d1a3501fe65b8d13039600bc16f8ca100ae020403f8ccd00f601e46848cf308ca0444718407f996e344c0e5802f05be063c0408d1307f2115403f43f99942015c040807d08ca34240ac81111cb10b7e65b83f9001a01cc035807700ea33346338d0919e60714017863319ce098c6808e2b093e11a468985b305be374432b43f98ca22dbc3218ce708aa342425b8cf300a632dc2368c67005e072c3408d011c56127c74f82df9036324402d8b6f010e041c08b83f905be343a340c64319ce11b46338b6f096e19b61318cf28c87190c6798e471a0211b41348c668ccf20cc68d465b88ca343a328c4691a25190e1308d170c6711b412f8c668c4b115c684461d88aa34222f1c7511a2503962398d0e8003000407245c79a2619b468285c71a1211dc09c85e319e6376468d86490c3a010c65b8e23100a37342218e41199a328416d86608c3b) (ReplayFast.packedGroup 6 0x90e10383ad04be086432381a3048602ca12fc0ed01d200a20b7c259080216ec10c8d5d035a164c087816f04a509660768f2484a7016c71e42438b2605ba116c0ed0459044e1ed83fd0225090606c8130806b0ff401a8e9684630cb46c441978496065a117c5b70bc908b6074805b095d08ae0b580d4844f0f3c3d4862a83ff065421341f3891611dc23f804700c9079604a813c83c3121c03141dd846a09c20edc93b03af0c0c4fc419f8076252a025c27b075e0d0415a85af009600a20cdc0ad124a038c1848778830b0fb41258303059d05f63158a671ac505ee33e84ef090105be0878ea30149059e0b5810e82c7173c0acc0d91b69053e2ea84830b7a01fc0a783bd076a36d400a8d48829f07ac0a785a282a70f84103414b8af207ca0a4c6830d09049e0938a868027004c35e41478026194a08cc0130d850236009808c822f004c31e411380261ab2088c0130d29043e00983768177004c05d401580260052085c01303b90426009861e8203004c32e40fb80261142072c0130c31037e009861481bb004c6b040d98026184206ac0130c1502ce00986028153004c2fb409b802617d204bc0130be1024600985968113004c2bf40878026147203fc01309a101f6009838480df004c1be40698026128a033c01308f10196009845280c7004c0b7405f8026106a02dc01302f90166009841680af004c044405180260f1a014c013005101161f18599167d00f61008203075a00d62c38db4806319f46e54013802608b41158dcb006219f401a803c80630a447038030804716040118d3f04be31f2011c26d04c231d2010c3df03e1006e1e582308027008400d832d002600c200dc03d0027006c0108605002617b4709401b8042008c19680451c2a006a022c02100460cb4018403f846a2b92011c023071a00f2011c0450522008c1eb80d90079008e0288021064e0e445b1803d004600fa01ec03d121d011601086130c0a104c010805706560c9c309860500b61aa402285b5121d015e0108057026608b411585330942016402dc6130c0a0aaa02bc0210c26181402d812d00ae1ac202dc6130c0a08b411586ab00b31be41b740578c2618146df8bcd0de21aaa02ac0c90b7a1754079864680a7137c06489de80a31394010404f8baa392a022c8ef0ec6244a018c031121d00f63ae891280430114028832906462214309860d0c0a08b400986170042015442b8065007a0354029804f03ca1f0c44f404f953e102c027405380ca08b445888b3113a014c45a403d910a011402880550c2e181430983230c1a215c1ed803d11b6038c45e403d881600f202ac05107fa07b4116801300aa0f6c6b8859502a62d246da825f19ae299202ac88500a2011419183290026008406a8065045a236c46b88ad11ce014e055824b1905014647780510ec2243a028ce07008b244c14880450eba243a022c021008a0f6c2db805106360e343fc40518c26183446d86cb0d6e0a5c1174045915a22140098021008a235c06a833101560fec54f804f95421bb2022c3d9030900fe2058d70807b2b445698d70806b0e6406c40318ec223ba003c67d0a06158470d85d100622d5c007831f0ac21b1439a84e3006a001c37f40398e861cf428185610306385c1cf40378a06158471288530a8100c6007831f0d8a0b6c01880370cfa054c5a4826116c100de33e822b006e14ec5a14037828e138c01ac5330dfd00c6222803080670efc02785228063040407d800f0ac2087c01785030ba2301429f8ee90e7a00c40198615078e10bc29140338d8a2b6c141403182de3652017c5030ac217442268d5a801f138c005c6c50831001e2818bcd1e76136a002c7070d061c22000c0051a2e00bc0008d19000e346c0058c6700621b5c36a8d011a1e11c42e3400b801633cc0028d1716de2dc4137826d1a02003c6734031800234640058cf3000a345c0178d0500de00c4673826b1a02171c22f847103c234246878837192200dc2f788051942373416d8e6b0cc2019c6664031800234640058cf300de001c68d8b6f16e2024402a8639008a30a46808c91048a14340b182a10cd6342421082d70e821e041738ca08017001468b826704c209946338ce701223402003c0051a2e001c680800b19e6099c1308c670122339a005c0071a02001468b8b6f16e2003c6ec825319cd001e0028d1716de2dc4137826504d6319c6798ce7008a058c12c4001800a345c0178d0500163404137826504d61b7c6338cf319ce0004648810b01ba199c65040018ed6347403780051a2e00bc6828b6f16e20ab412c8d1b0c8a0004684845d08be001c6874001800a345c322802f1a0a00046878471058e344c0e181db0a1e33046664001800a345c322802f00023412005c02f1a0a001468b8621001633cc133826118ce339c2e380450ed6078422f8471106a34746848d0f19421b74249879f0bde204c6488d83054a3834177835b196d002e0178d05000a345c31080310016339c1368c670b8e01bc6ec81e1106e11c468d8c911a1e1b3c47d4031805e34140028d170c422dbc018886f1a3619143678373009632442ad819a806300bc6828b6f16e2005c006807500fa328468482a300660a9414e8c9105ba00c40cd4033854608fc12183570bfa17fc16c8255050a0b5a007c639054e25bc120800f001a0d641ab8e6d05b2))) (q (ReplayFast.packedGroup 6 0x170451885a90996122c5088089136626540c387a70f2e355c41e878310da1a4c2f080e1031e27e42a5827b063e1b1400382f308a60eb46b782b5174a1c02044c761142200e4245808901461d845088089007226cc2e08a310996122c0498687063e1b1433e856d0ba21c0422983850341024e2b689f9088a262404081db0a3d022601c876113660f842e08a310996122c2c78089146615842dd80071bde081c4fc80a70716038c08f844f01022622044c5a909960782021c33902b60d5201cc039184a1d8451884cb0916010c19f839b0b1e17044ca80ad089210dc519404389161d8401c80890ac2140c79c8a11041e170422e8a31132a27e45108187015a079c1e983390f4e1eb43f788770f2a010c1e1872f0eb60b2c16181208087265450885610a06163c0ad84e3088a19f434588f7195e010c7044089811230942e08a33146226540568449012625aa01cc7610916026c01c809f0113132c5184039830200e42288735173a0d141db80888073158433b872500721d4a04fc9bf013e28cc50885c10b1e07860af855303c2178207dc7a5160d026e04d833f07ba03340bf8209092603ec226828114fd03ee11d843301f5124e3608091086608ea246c081088a15a44c4448b8ec21d7451c448788ee011c23f437d863e0df223cc7070e0a19c403444758122113423744438e56110a228c02f01f510de017823b085e03ea02ec5a50ba607b42b48c17184a140c5978451086e017406f44738b562652225c5610f9610de2b087390895034621b80d1094d11c630485fd0e721cb43a9446f8906137425d42858ad20a12049c56d034e1114271868b13ba2624285809300fd028e00385610ba21114271867d01463014236c477085e0242142c4dd0ba2111433e8285055511960e1839e88b737e45f243c7980a116c1a3846481130f1c04440a389c6111405141ab888a06aa235c91b0aa62512234c5891cc9119e353869f00a111964ab845688c3121c02d427f893e2e0c23e40998d96026413f445f87d611761fa89f0887f02f421f445b905e010c23e44578cea19ec0284455889a1ce42a244538d4602a42a1850900d21cb43388752857700b415d44518d1213f2225c50301be0ab4221c43519fd10fe06680648857162c052427f84fe0aea213c4c518f106860d481a0871702f41c5423b80d203ec33b823a83170f842c4850b02a63524066818a877b113c54e409b8ba60994140809b077a0ee454984148843092c1b541a1834200a220dc75d1385105e20a83c88147028c0d4880288271d1c23e43f98eba25321f1c75d12f50f1e03f81b300ca10541ae43bd86ba0192140c26505010ed63b0893a813f0e141cb40778ada0e1479481a7153a156470c80770b1200a404f8152872f3c9c1db8f29034e03e406a822b1e29003600c800d03150e4634980e3163107866d78b06808b2c441f1804518ee07821a5c7d107960f9c13c834b17e90e2e066802885b3141c16c4357810a074a17bc2f7073a0e2c17b8eed06ae29421c6c3d303f50e2e1c5839d05ed0e2e0ee8a4e870b0f845914383817a162406a80b302a90b762ea87d30b7a053c73f82dd0c8d0e062c387f686af1d7c51a42f782560e3417b8a3502561d7c1c242f792ee0d5c4de8391128e0bdc1c5838086af251c17b82f907fa103c1ec838285ef28fc4bb812b128e0d5c4de82f7140a0e2c1c8c99d07320e4c50c877b14510e2e1fd8a3f12ee04ac4a383db1d8e089476a840f16d6294441b89e70d5e1a3c46542f781c61e743da87970b9a0bdc2db8ec70bd2029c263837286af087c1ab43859c0e29421c1c30d13cd0e061818a0485ef267405681f705ee291a1bfc7551b490df6352872286ef0ca419e411f8f063b0408f43738ef21e0a0bdc4290ae205ea1b0c5710da504ae0958a4e80270f84009435d89162aca095c12b03b9061619c89f48257293c177894712ee06141ae832302562fc44ce412b86c2083c09543618996259c51f412b93ce02ac1cc8a1902562a8a1aec18506af0ff42ea8db506ae35721adc32906e90d662d5899c86af28144bb8947072628a456f8f1114dd0616527818503bb1d8451a4185949e251c0c289bd05de25dc1128ed5064626744f38f2d0f4e1eb46ab87cd149a1e0c51480e107161b141788a190492021418681dc869f38e4551418592ee251c4de8a050f3a1edc3f587b90fba0fdc0c243418f6a1e5c315839914310cf63528db6858b038c1f9808506060b120c2c9bd072628a40c88947140a038c125897103090bbe3ae8a5080f33c446d180791d290b9e2db8ec31a9201240b1c40102c6027c43a404b80d2012a171c7b50f6e1db43f588ce85bf29646dc42dd817e02ca11fc3fb1b1100ce11f8eb900650b660b98b3e85af1f9c3ec83e50602092c4dc42cf821e0e0a164c729165d0af633c8708855b1ce439a80508557111424184d914e5051e1fe85d3028e108a153c3e1018e0822152c5d300ca0882151c4d911990a86214817a852f113c148c0bf019e00a2145c205075a3c9a121c4af019216f43e9816b0485078e04f81e308960104014428385063ca40ba816b04bd0a166028477085602420a7c0f9029d0a0e0d38f271e5200f41db83ad01da35244da810e828f051c6da4281951e01fa137c32917e109b6079832b09a9099628581af02e20cf2130c25f0b41) (q (ReplayFast.packedGroup 6 0x14a4156832703150d761fa8b348227174c08989be83e7138c0f94005888a15a433e809d000a27121aac4e513b90d16351879886371a3c4ad40478ec2011a052c41501490b3e00882ce845705d4115404387a6010a161c7550a0904be1f8812e8567122c6d8408987960222156c00d05ed049e0358126825f0654097429987aa0a62122c5ab0bc1011e2228245098e14a44b5856909161b3433e8989055a11dc023861b0566154c51942b39a0e2e3c6888e27087907ce2b484450cfa262415681f308ee121c41a80470c6e2ef20b4c3f7088a17446ab8877042a084c070818f02d2353435a87db0a9107ce2e984450ad219f425e81f313b909163b089f90ec20912152c18f05490916122896b125a122c4d982b30a96154c51982ad8a06174422284e30cfa386c6028477085e0ab40488d4285670fcc3148191031e0a94510426189ca05a2122c261048a0ed2152c73d0c9d09863b089f90566122c27580f3036a25ac4ed8a2107ea09e413082a4857306bc0d9810e854b276c518848b132a0a940f38b3b074a15843d387ef0672284419f844502d219f423642b389160aa6195818a854b28c44ca8a3313b617042d480b10891027627d899680bb017439c809c84c3093c797839e849f174c132824f018202dc12f80650435093e2e9826502fe0984032825f036d07f61ea81e7067207f20bfc3df02fe0802122c761048a093c14ec00d04ff1d844ed42458ec2122c13f85c112d60a0405785a90ba227e40bb89b3048a1e5442085e10a96154c519844509c619f41b18c0508ee121c0d7842f00fe02440b442818ec228c213fc00d13b5093e17f89f8848b123409241db8f2a19520dbcd5d077210ac323418394d627720b2cb390112384201cc3fb063609ec1ec83c5056a3ac41e4402b84f600aa006c00d050200e20a8c5c108d6247c49a8945123614c449b40619e2201820a4c39514b9003600683f881af289c2e8881f1ce20de42a440378ba200bc01b4047808e10e2051ccfb19da098c62f4061836a2aec030403791aa00da04fc24b19d9026e387841680bb11142aa84450ba205a402e8d4d02c902661fb86288097068404d402b849e012c01583c880970d0c128804a80c306d44f982a480bb1114421400d80723b542b4800d00ba062a006c09900720e741cc83d900ba0e4c00685d100c2103c1dc844509b2028c0a8809f01ae3ba470e8bc1036d028e56a8c1b1ddd027e2e88039001a0e641ce809907b201742078445180a13641dc83930cd2054406b8a87013e115c5d281490569026601c839d07320f6402e83930ba2026422282ab016a30146ff8bb5081e306c58683b9048a115423382b4813300e41ce805d001a0f64030840f0776076c60d8de919361f02030c03907b2018402ec05d00720f641c9839908161d1c33d86751c361674051405d8ba2017401c839307320e74334844501323ba470e8cd704fe0dba04cc5d100721114602839d0732017423880990556136405a8467056611fc035845a813300e41c98669088a0e74205839900ba0ca400683d9013e2dec53d868b0b3a060c14e8dd70131027e222847d1d660dba02ec0390ba60ff46da842300ba140c04f845919ae011c29187431c35027e2e98db5035e140c222807f1c3610c4209405d801a00e41c9805d0ba60ff46da81af031e108c0708399076607b419482f907b20aa40408cd7008e1114602834712ae115c23b84c702461e443c987970f4a0f8c0e98553013e18ac4cd42a980720e641c985d307fa36d40d7842307b20aa213fc8c104fe14f43a942a98ba607b4222807f180a0d1c4ab845708e211f4219805081330aa406b806d01310aa65bd8a87036e026663c845501321312147c59d030508ee1fd827b07b2109411d828f0d510a7e2d4896c801b00e400682818652062e2e885690cfa138c22287070e1230143608068829b170c2958692801b00341cc8038801b354c006410987b20a02006c1eb00720f642e8800d073a0e4c2078ed5077215a4222810902a203340a685030b76218c77482b519ae09fa0a6c039001a0e7476a83d9072604242e8840f077211140a880cd031605320edc4450ad23534161415184760ae40a486a8829b289c222856907c6386c345874719ae09fc0a685531455053650183031049003601c831b072600341ce8109888a15a42e88109161a31e4774818a821311142b485d103d60f641fe80f91b6a044c084843f035e0f1c220400d80720e7401c83930816174457a84450ad2301418d81eb07b2003428185bb005e37bc6bc8165068e0532006c4450ad217440f5818b001a31e46ad8e1b053e05441e489570b3e1b2c5ba414d96ea167c154400d8ba211142b48c0503d6076c104800d029a36544ab8c7908aa1b2c26241db888a15a42e8858914fe356c0ed8e1a8587174422282b3097e356c0b2c6890d9501ce6fc807302c90ace2c484450d16386c421873d16190a0613d831b056636cc11dc2b90c720aca0edc0991bfe2bec36541838b361c441e440a580520e2c052411f84fa0d72051c5090e22255c028409f8eba285201cc0390769026e2b5868a81130f4c4ca403989160a143b080390b8228c42d484cb091602241cd809b0b1e26cc4ca80ad089228cc00382c513f1026e0c1858f136628cc1fb85530c520644049c38f144102262e887610072) (ReplayFast.packedGroup 6 0x8d410d81d302be020451988f70ae2111c2408247145636a466841b185f6065466741318732001409881378aa20e4c0dd84130f4204dc0ab8e970b7606c4398819500021d2466541b1941a057c51241378aa2086c1ee81d082630bdc1c98399030217044de8a0513ce286451481e904f20f4416f82fb0eb21fc204ec08b000a04c404e813682ff1cc40ca822882fb0c940dc41378b82265451a827f0aa216a405883d503f61e5c41e85e109960ed409b87a70fce0e3c0168a2113f205c612589c6826f03cc2ea80b10b520f540fd87ab0f4a1e9c3f38a1102b615440978a21080204dc110409d800a08cc17b8393073202720b6c4cb027f17840ed8840826f063c0e8413181160014098827f132a28d409b83c68263001409841378e360f02098c5c102620e642d4839308261e9c14f89851322264c39882de8263279c4de899d074a1e9c6ab840d02270e4c514408b800a022c0898a350aa217042d48137027e284409883b5099605f42f0413187c2031c195833b02fe080427681710b0e097c098413f827e0ed42a885a90996178441d87e7025e288400981e1146504fe2a885a9027e20ec2f084c704d904fe3f3812f027d04de2a88995026e28440b6893b099609140bec83f0f4a0e3c1e1416d826e28442a8832b04ae1ad41c78a210e62065416a887b10fa07dc3d28777146614dc2b8843b17da262209bc551154614b40ad87a70f56131c26587e70f4a0ed409785d501e60cac51084010442063c0d881ad039e01641744113855e09bc1c983fd05ee0d6c04ec5a9013a132c48e8935126e0fc4398819502f902762a885bf0bc2027441f8993082a247204ec5510b7e1784296883f126a1054506408b800a17042d485d702260f8409b855102da0f1c0f4819307ee0f0431487b50f761ef426384cb104621fc1da80c70656027412b808b0d461ad40488a3305aa1d6c2808a210e5e16141a1848f05ea145c0ab8715135a08220b6c09f07260ca42a885a902da26bc48f84cb0bc220fc20ac7a5069d05b62a885a903260fdc1e086290f76131c265887f082e24da09bc12b013e28d2089c0050b5205b42a88113132a0f1c1e0819307ee1ed43148c7f03ee131c09b8a1082270e4c08985a9082a26a44d7898507ea1cc40ca817d073226aa20ac393065215442d4819307ee0f0431487bb098e21fc20a841785aa1ad420c441587821ed43cb85a9132618ac1cc8a0c8827355c3f383c1135e04bc4d543418f7621fc16a416d8b8216a451a899d137a0e4c51483411b71027e194809e826f28cc2b8813702d90f760ca89ae87870d3c51043bb87da108219dc0c707c22a3c0a9820104b216340b884150675022e2dd80c707c20cac04540138802004a1a9c19303a50d3e0ca835685db0ff41ad403583aa074c0ab818f006908fe1c9893683ef208c3cb85510b5214040ae81f70fea124428c421b8aa22eb2098c21b026204ea078c0f105da1b420c0c325047d04fe1878a208117060410481730116016c20a80ea811703bc045813e806f03c41c986d11e020ec417640058ec200145188037000a0bce3ae8a4284e70e4c0164037800a25b401b8399064600141398bf1020a0e4c612800d078509ce01b8225073200144cc89b70776284c1a7886c80bb0c8c5f84005806e087c02e800512a1017600283e3000a163c02e800d000a00dc1fd832307260e641fb81e91236256c4b48965099602bc186833907a208d41b980e10d8a0bcc13b876880bb00141f18005006e01741398036853b256c1d2894e80bb01742c74151861a0312002c151078e054420d8151000a00341cc8393134a247c2e089af13560fc41e88339099616a432a81e1046a1e3c3c8879513761f9c3f188410ac219f41a98351038e17820a8c5d707ba0acc00283dd02a20a7426585c30caa1e3c271816887bb0f740a884cb000a00346cc83930caa170c3c78d571b72103e3ae8a2e87bb001401b832302a2003411283dc881728340f08a2487bb0e4c1fd837501b60f74057830d19090f764c589d50ef6275a0a8c005076a00141fc803707f600141918375072600dc003815086a70f446b18339046a1cbc5fe835285d3020409f4273864a174436284eb1df61c1c38284890cee1ac2016c6c5064a03d4139402b805a00aa002c00505d10f1e3b089b285d3122c0c18036800b00dc1fd83211b1200dc002841b05d20f163ae89a085d30c841fd85c306ea1d7450e8aa30f4e355c6dc818b872628ba002c18b00090a7e31583a513a909ce2758b4a830703d4362826082270fec693405d87f609ec78d4037806e09cc023c75d141500de02e85dd0b52176c2be85a5008e0a7c4df8c2502261d744918a43006e0b1460f403789da0cb401b409f84620ee41cc82e880bb1d7404f8a4300ba060a1e1ca2313c626642908a12806f278c2b082fb006e0e4c69b824b14450eee0c8810b8726288a04fc04704e60174006875d12f60fe44f6817708360fe4265875d13da0cc45f8865513422e643c8405d84e61d74023897b06f215a42e0875d09ca01740b480ef0f4e0eec4d0810b0726292c5178a270aa6027a1ddc75d0c560e6450e43798466106a0c1c047072607cc0c14363925627544ad81e113c90ba61ed80c705d227a4220427383e6011c0c580050726060e222856909c626241398182800b0cb427580048317)))) (q (q (ReplayFast.packedGroup 6 0x4b61ca8a2c80470acc50d8a370656008c4f540b188020562011c32b1c1e02c4192802305f20c3c504827907ce08d4516812d067207943f0835103ce055c257899e825b282434c8a2d067213e2058ca3700460a1419582f9064a08c44e083eb1c1e293c1ca85f912f1008e01182750565008e195832d064a04cc0118ec9143627ac33882f9032d008e1968a4114360cac4f583d102660c9417c8023048e3c147068eb91d963b140588a0904f20c3c50483f5145a1a640f28aa509362e5a058ca4113d60c3c1cf8699192e32fc69d8d41016214544cf8f1d1491008e196832b13d60c9417c8a37025a13ac011412d941209e41fa83d1046a28b409c81e51ce23bd45c68759170d008e122832b065a27ac11a832505f2008c0968f2f0005008e11a86cd020e336c37f86b504a60e5400f8023146e100411a8cdb07a2290424b8499141201ec1fa87cf044e1f644cf82d105a609240708259045208640d6810e804734c4011881f106634b41bd8ca284a73bd409c8a36848b0cac19689eb064a0be43188197861e0f4411a8255027227dc50f83f504f2092c5b981e482730f4411a83eb0d322dcc5048253145904ce1958197197a04e450d89eb046a336c09982451482338424c8c80848b065c09c832b143627ac09686f1197a08d41308002832f19f40cb423b89f631aa0cbc32b064a065c40f832d05f208c411d8395003d08ee196832b05f213ac51b847f0ad208ea0cbc245065613ec37f836f048e38340cb847a84770fac70784090ff6355c4e083c1149d08c650d823b07d6383c4f589c1141208c4516425384f2079211dc9d907a208ea122c32506561bc437d8631048a207c6d68075097d09161958f0506dd08ee4ec89f7141e26c450f83f5046309e40f481e4839332c465281c918a508a666d85810932324c64a8267189d088607f8ecf05a905a62e48168812f03d404b82f0841b0cac02c40ff8b8a03fa0fdc18f03eb03cc10c41d18f2e0d2c0fa419b8fbe0b4a047c1e7079a056c0cd405980b2023c0e841e586721fc43f987590fd627d20edc0ef0051016614686db077206740d180b300b203aa0e8c6db01e606740d181b980b204ea098c3cf0261066e2d880b1193a1eac3f28d4f06720d441448386832f12e409e418b89ca07920bfc27d01d505f62b5835482df0c4c204416d86821baa09bc4c10ff604da09fc6770d461c2209bc3e70602102209ac09108f1007e4bc8e07003d04c63d48b8882531cc43eb404981622b941d2401f92f204a409883330b9a04dc7638ed3003e01242b78134826f0ccc48d897b0262256c4b680af06361abc26680db09c23262098c333123625ec4b68ed512be04c44a88111083a0e644a780e112ca02b41068d4b030d04c618484cd0b92038c0cd8373129e029c763412992f61d7c4b540e986022e2c0cb408b811618aa04cc01905e61d8404c801914620e640028019147e154450980e907fa0e4c1188a2312860654097810b87460d5a074c019000a04dc51f40e58f6e1e941ab40998ec200640728099003228c400c899914262a8c3d387e7025e042a072c399146102660028019147d01760dd8571199500d61e5840880331d8402e848b0032017400280990eba2fc41fe85a905de03a41c985bf0aa217845178035107e06543d281d102ae3a5c22085870252357201ac5a901d20fe42f08085107e1e9401a40998eba017400c80e9000a0bbc2a885bf1342039404c40e9899608cc1fc409987320262072c05d000a0bbc2a885bf003216a415783f90996178441f87a5069e062a04ec3db1dad02662d485e1107a1e5c29683a513a5006602e80188117056c58f4019800a175c159841b05de15440c9801907b6022c26384c909960fe41c98ed7037628bc4e78cc30496282a00cc41b000a0bbc0c985510032022c26489a107821c6c4f6408b8b52026200cc00505de175c1598393003200e62eb83990565006620d81930aa2175c15985a90132131c26484cb07f2006404589a080330c9c1ec83fb01ea09ec12d823b083e1b1c36480c31cae38cc24e855500320f2401c83470c021aa2045c5a9008e149450e407d86720eea03dc2fb16090176002808b013a04c402e85c1146a01ec1da827f099616a42a8813e80f70014045809d02620174074807d146a12ac5198a21032a1cc4114877710fa0b5435a80f309d61b6c5e684bf0f0e1aec03d80e481d30014045809d026201742e080e902da05bc17b40ff832a1cc407f416f8aa216a450883b50996178441d87e7025e28820b6c0e901160274098805d000a170413f8a3514220f442a88a21032a04bc19c83f10e621fa43f687eb179220a435a85350b060d743f989f904ee05f2074c00501160274098805d146a15442e085a904fe01f40b683b480fb0c3c098405b84b205bc074807d04a6016c1d780c1021e036469c405d800a0ff402e83db04620e641c982f7164e06e42df85a903b605fc26384cb126e24d449989cf03ef08d41258cd282ff15442df85e110761f9c41381f702fe102c49b41f7942e04bc51241db8b5224ac265836283730f6c1fe85bb10b21fdc27b8218826302740458005026206e451a83c7071e064c2a883f714421cc4182866309fe28cc2b8836483730014045809d026228d41e381930aa216a41fb83c10c521edc26387a50cfa064c508827f0aa2) (q (ReplayFast.packedGroup 6 0x9c04c80cb02ca2b243d38d571422017451083c1078e10040fd8d28811b1d841cd809d011a04ac017408d9422002c13b808d078e269c0f1409d94620e6c0058277011a0f1c508809d0b7e0cac2d583f7014d027600582770b5616fc13f83a50f2e20f404e85df09f619f404a8b5f048e30ca04ec5e1098e19f404a8b5f048e03aa046c0bb0119024627a8159186502361cd8a11011a08342ba80910bbe00cc07540918aea284413f84eb006630ca046ca31001609dc017820d04fe04cc4fc83f504f207f44d18a2080371bac0cc81e90796006c19c829c80bb06540454053931608d44c8400b8bae002c0298f030565014e029800b01320f8a029c00b073a122a005c761001602340bf809d1e062844065827f07a2163c27a85bd019214a402e813d078e07a41fb82b10f6a1f44029835f0d1a027c03789f904f22fd419b8b9d012208b417c82350529027e4fc835d14410176005808d02fe02747818a110b1e00bc0af805500ba0f1a04ec00b011a05fc04c858f065a027c1c9819709f619f44e78dca811b0234005839b09f619f404a857b16be31ac04e8d91072a091c6c5836e813b0e740178eb30a9a07b2005c09d0016163c099848a8017027404c848b09be0c94005413d83e20eb425780c9027903b60768e9500da050a053c4fb012a045c0a280e1014e085471c838c827704ec0b580b903b50a8e285804a84b7137412d4037864600da150c3d3170107e61f4840880930f5402441f3850a07ca0c5c967031505660658158828f0f6c0a3417f869207e205cc0b902fd02660e18098853b0fb417141e18b4e0782135c235142d08ee2718cda83c70e5451040eb812a19f411d84fb0af603aa099c32501ea045a075c26b03c628aa046c1f1076212bc0b587d3019203ac046813284d719f42bd839504d507b640f8a2a83c70c9440f419d87d6281a08bc0951dfd03f62ba85b903da174c0d385030a82158c2258757090a14e207bc967022d01162b9804480c736d410c859101fa03dc0318b3e825715d404a82a0807b3ca40d3856d072e0046008817503c600f203dc23500f503761cd802681470c3442f402782560264013834903f20df4245802706923b540fc4027804e0672049c29d12d9009e013812a8073028c67d402780720d240fc80270a9615442a980930e5219f427782c906c21d4c17b806f0059024e1cc802f8ec228ca013c02701ba0e644388157005e0f1a02ec3f7043500be1c787610b860e646908a20804f1d8401c83990546009c01780dd071e28d40c9805c804f0a8c1cc827f0ec20e6413b8a33004e1e9c6ab840d01250a8e06e8399078d028e6768c3d0146097475f8cdc853f0bac172869702850a666e58ebd06390a5e24182a2851302d417082aa84ef1d844ca426b88fe120472b83bf185d094e67c826b1a1507e61cc876112d6122c00c81a3022e1d840fc421b85621edc3d2821a83f302644d98277095611cc0fc86a50aa20fcc0c98629098e1ca41b041f9813212ac1f9847305621ed43cb89db132a0f5412981f884ef26cc1f9827714660ac43db87a5132a057410d42778132354c4d9809907be0fcc15887b70f4a1ee43ee8a3313b6198c13b893b0966055c10d427787e6038c3ac827683df024411641c1890613742e8846f0382113402f81ee84fb0a14002427785fe0b4a00cc399003108b638287070ce2017a028c05f1a8d0066028822d04ee0e6c00c897684ef014451f822d845a014613b81dc805f120c2e8833f0a0615842dc802f0886017c0288091107109de142848a84db16ac4c2417d81c2063c0be42658dc21bda130c9a50156247a116c39b0009068e4f7839902e71d844fc4117834608cc08b413d80b608b40b98219128204f20d1c1a3073a045e08b82598ec228420d1c1a3022e09063ae8a1c843b17541ed8237029e2bd2103c24107fa07b410e8e9483471d8408b8a11003a1d8408b8a1107fa17541c98db500f2098426e8b7d0cfa0dbc5bd82851281062e2ea881f095211ba03ac0751e49045e1cd80dd8ec2037408b82330b1e02640108994822f0e642c7876101ba265404c848b022e12ac17b8a330346062a08bc917022e122a0c5c917029e2bba08bc33f04ca174c08b41478b7a3a5c0a3820681bb1d8406e83990b1e0e6424580990316013c59d8a3315921e9c43b828501e6175479086b5071e28d416a8a20809f13d40f685d504b6013a06ec76101ba067604c812b8732163a087c2ff04b1037606e83991275037601c810f1e5a1e9c413839912d6175c09580dd146603fc049410f833a043c2c7419d8bae0674095c285025506760ce82ed01ba28cc33e890303470e3c35a82211441037626e84830baa07b406e419d873209fa087c2ed12b5013e079804e81ab03cc2ea828d0db60eb40ce81a3021e0b3c0db80d484c302644b2425b8d82120c161809100be10d4579418b86560cf205dc0f30db606740d180bb0315096613c829884ab1cdc5d0425382ae1afa118c2f70d6a0aaa06ec67d0ae21ca42dc8429119a1d4c23b869b0d42037208bc4dd00fe08c47908e0b0d42045a122c28505ed08c62de85d3090601fc0f782970979032e27a80cb0d4a159415b422987d217e20d6c33907da2fd4256403787fa00da0cbc3db164d056627a8b7c82733c1476487008047008c19682748267137c07581db0279) (ReplayFast.packedGroup 6 0x9fc01b827704f2014417f83d10b5600fc691403780ba00dc04c839d12bd017601b809900a20d24002805d00c20f6c00e8b27073a25b44ad84cb015e08d41c98cdb190201e40458b6b058d018602e801d006e0264028839d12da253c0c3890500f5017601b80990692001402e82ad07260e7405d405d806e026402e839d12b5017601b809900a20e744b6817712a100de0498061139a00dc2de83db00a20d240028053046a01740a38e97073a35ec11b895f017e02141038c5680bb024c0308349006e0f6c2de805300a200141ce895f050a0172049cd53006d018601b821d00c1022e11a81f718ae02144b44061800a09141a4803707b616f40298051073a01844ad809d134901862948051000a01741a4809280bb08d40428c5714d613bc00140539c1a3b2c10440378192263c0458005006e0bdc06482ad00a20ecc4a783fd0692014c1818085072601844c9824b04e2037c02e87c881bf29a465e8b728193022c002803705ee0ecc156805101be03243d587a50f5a1e544e6895f0156056c071cb070bbe3cc206fc3b301921eb43ea83fd00f6056c3d587a50f5a1e541818085160e07342ef818f16a6048a03dc3d312b602ac03d403781be263c1ce80df00a2253c2a88393006e264a06fc37701c60e7402880c90f561e9406f895e81c70e74028837707ea03243d587a50f5a1f546a780e301be256a071c3d303ce0d2417f82790156043c14983ab0d1a0d34053829704d5037e0ad80918aa22c1a01fc0ab007d022e0288005073a024417b82ad01be263c1a489cd12be08d40ad84dd16fa022a06fc34901be253c4c280530b860b1426385df16fa15a466e40df800a03243d387ad0f56355c3ca87a50d2625440ad808506062c1c2ef8261024903262d58d231546256a048c0911352263c2d583f718fe257a048c0510122253c4c2809d8aa2064c072873a812301441a485ab01221494049c393017502464a8815b0aa2020655180fb0f5501761ae898a80a3001402880c9012602641228093000a0ed404c821d123a017411f4051800a0ed42e0891f0192024c0288081013a14c411f408181c6032404980990b7a07ac002808105ee174416180de8103032404980050122247c1f9819305621edc3d280510132074c040817a81c700141da839d000a247448f85c1076a024c028815b1a4208fa06fc25b0381014604c855300a216e404e4051800a152c2a98551013a0bdc2778b2f085219cc390805101bd0326002839d0769027600289448127001448d4091800a24ca03ec69301c60fcc0cd40378672065408583ba80630c7c6ba4027879605ba00cc3cb099d002e7068ecb0405001600c8005004e0e641204005804e00640028f03078a00c41f18aa30f4e355c3f3800b081e0e4c00c400b804e002c00c840d083604141fe85d3008e295403e4031873a0062002c00b00320e74002402780320e4c00c800b073a00140138031019600dc4ea4039941a10344d5403780320cb4005839d000a13d40138159006200dc2ef8f03132216ac4b28039012231ca01cc00b00320e740028f03004e0564018803912ca26440ab815d168e09aa01cc02712ca264401c8cdd02ba158450b403799f2027466d403180320e4c0188019073a009c005800502b213d4781832d006e2a8c0ad80918f561e9401380910312158404580930bbe33e404ec25304d209743388c5d0cfe33aa049c1d5010208f2045c027011502466538caf195609a42ef81d48117336c2ef803999ba329c2b08188806f002c00c839d000a009c06584f512d2256c19c82350542336c4ba85df011500c600c8393001600641ce800509ea009c0ac8f030196014c66d85df065a335466e8039013a1d441fd829f0e0d002e00582ef001600641ce897701323c0c4ce802714322a8c3d38d570126002c00c839d12ee0264781899d004e286401880cb06b20e4c01b8091145100c60058019073a25dc04c8f03133a2a8c3d38d570062024e2e089bd1b72044a018c2bf001600641ce89770132009c27a832d072603b46d181590061024629089c88033122c00c800b03ba024409980188123001407a83148117158466e4019811609f43b08018811b08d432c8cda8033022c154808b001600642b6827f011a09640ac8091046a1962046c00b0032096413f83d113f209e41ca845f1462023413b81e7074a28842d687a6811b09fc005801904b2022c1ca845f050617041e381e9013e1ed4109817d0429022e0ee800b81920234049832107f60dd412080c9012603ac1ce808d00160f8c1e2841b0aa2064c2d5808a81d70fec1908ed707620e4c07840c9819205fc0468241011a002c1e285ab01920f8c02380930a4a0de202ec5ab00b903261ce809280bb154402e40a78a9a0582049c48b011b02341cc808d073a024c1c982af0196026405d4093811a09cc0468393012502764c782fb1315024e053808d073a0cb400585290376024c0ac80bb013a064c2a880c9132616ac0458a0c819310343db87eb025205c40d1409d8aa209b44d7809d00ba26aa05dc96912a204a44b24093813225a44a886eb0f6a1e5c04940a78466023201cc0390ea2372a04ec97d1302260c4bf81b1046a25f2046c08d004e096404e800b04ee02342c780990aa2056c55187ab0f4a05ec04081d4813b1d840058277011a163c01785510b56))) (q (ReplayFast.packedGroup 6 0x450d81291459006e000805303ce012c011801b072a286c5278a2d0e621b6c02c821f031e27ac0d68a088037000450d8a4f1382294c0998a09003604b2029c001133e012e2bc84e8808f000401b894a805f003417b8f29005e3c9a01bc011001a0bdc2b68037008e00aa01bc0011dc20632008cee1001a0bdc2b68011006e003417b8001009a0c441f5818d009615b402884090ff6355c4368783031e0384029879d1411014e3628445084d014600089c0809b00044f540498092000440e404b80022742024c001127224a417e8930806f0e7400bc00d05ee15b400b85cb0821005e0008017001a0bdc01b8039031a0c7c054874717a100de00682f7002e0e1434384d303420ef40144017802e00da023c5cb045d00de00682f7008e1cf4202803701520e141f0856d03d6012402581a90099012e44980a100a1012600682f7008e1cf41c283e1023e068473880491a92162402540498092077c6054047801a0bdc2b683e100ee011c0398153040207642344047801a0bdc1c2856d07c2047c0d08a9d053611a46a4844f008d01466fc82bb0135013634584451312375c147404580020114504404987c207ac0ba816b008e167c04d404782ea05ac05240458002286c51683cb026d00360068f19007d00367708001143600040068395145a04a4609400d9dc2003401e803f8002067a01ec001143500ee000803a805f0eb43fb400d805e00f40008a09005e003401ec5b702950036000803d005e00fc183801713d60f9c2038ae9001a28b201fc001073a28da01ec0390b6e052c01740398002252a017c0371c2a0004504802f1c2a00da017c001005e0f9c4a589c10e76355c3fd8026806f3b84019c00116fd00c6000818c805f0e74770802b800228da004c00104e900161d68db480070f840f586870d8a0c7c13d83ff06fe00c4128802b00d20ad2000c0030002037412c40038732000c000824080070e64000839d12ca026400180f70065000e000839d12ca0264001837713a9000e105800300020e744b28099000a00bc0d18323072600e43da87b70f2e1e9479689910b7a021401b800905ed00de2a88352805f00041ce89650132000c00282ff0d261ed43cb8f2d13220f6c2de8085048a064c2a886930f6e1e940174033800226aa001c001000a24d2000c0010006122a017c391169e073a001c02f07b6000400283f9073a0f8c04c8349010a000c20d8bf11aa60cc45ad8b2700a23662001c39d00020f8c01780050132170c0018d99055a0da406985510326055c08484c307e6011a001c39d00020f8c00283f9010a026401785bd07b60d24143823500a600cc2638483094a315c64d80b5000500ce1a4802f07b60e7400083e3013216f41438053046a136466d402f80020e741f183c5005e106c1fe8aa30f561e940ad85ab000200141fc8085160e07342ef8551031e0bdc1568afd1b320384051402f873a00041f183c515461eac3d287ad0f2a1e9c6ab815b000a0fe434980471daa366405580e2802f00cc0b5822b005e005c1c54033870a021c1db83e104020e0c6a4402f8baa05d40b5822b00fe06da006c27907a20d24197824b046a07945bb8ec51721000601b8001007a163c04c8967078e170c26e86c5006600bc2a9815f000a0ed40f08b070f421e8c6ab87d10cfa003414489030dfe0be417b827f0d1a03140868210807b00dc2bd867d00020d2436284e3001a1bfc18f8f05011a09fa004c6c509ba0024284822c80670124019858f009a00fa019c001008a012413f8235069215d4019803f000a0ed401e8281099608ea028c23518ad01260008225007f1d8401f8001008b0c7c007403f8002001401b83b504ee09fc79687ab0f4a01142c7815b007e001404883b4808b0014000803f006e09dc00283b504fe3cb43d687d50f2a1e9c3f380ab000219f402280db1462132c006857501560d2417c8125006608d40248c95072a0e9c1d4826714421cc41b64045808a1a340a84009862a1b1439184dd09061c1c34686a114e6002408084b4807f001c17b403780020c8c007400d8d8a1aca000c03702e6003400080370b1e026401f802f02be01444f0827680a3000400282ad0aa20204028403f806e00342c7803f013100363b0800500020ab42df800d006e014402e8d91187219046a98a31099605342f083c710761f9c5748a210e62061202ec037000a0004156805104ee02240f3805d1462132c0c380ad0f4e1eb46ab87950d260f1c03083030241018643b80e11e5628845ee82cb05a9017601b8277000a000415685bf07ea00fc0178b89014e1e9c38a88770cfa15ec481898d0ea500fe00086a5052d000601b8173006e09fc0008051007e00dc002858f01320fd4026802f02be01741e380610d4219f4197818b0531018601b858f013200141978db680bb163c04c82ff000a01f410d8230809b026401ec67d09de05ec214857105b211dc03882911b7611845c940018ec200fc01b8051000a0174518892d099602bc0bb83c715d22884000803d009900467948397034e0042026c3390b8209e417f800505ee19042f0883b108221dc3ca82d502420b3427c4001840a05e42ba828b1e3a0eb417b80870e62013400087430a45017601f803700ba0b741e3405d80a20bfc01b800503d21a4c03e87b50d6a1d6404f84dd127e01bc000403f806e) (q (ReplayFast.packedGroup 6 0x7c006808d1c0e0cd4042c08518b502866ae82190b0e080c22c877280cb003404f8039003e0e7c20085d51aba0384032409f801a026e187839e8117087c490406d811601b422c8a8710e5022e2e78e8b1b6a01ac1d68a8a80ff082c187807e80ef003401c803b003e16f4045800b00ee08d404d409d801a01ba04dcc7119a9017e02f8080812f0f2c1144093861e00e2047c30100b9017e0ad80448023017c0084025995e0094645406580ca00aa046c21f0626075a044c39d072a00ac18c8006807700ec01b400186660002041c6cd0726001a03fc07f000d0006000806780120e3c003405f8ba2017a02bc16b00ad006e203801a806f041c01b406386160c04044405980120162029c47b09721c1a004c6cd05661b340044043805601340ce8086805b1b340034029846a00f2012cbc517a90076173839e8033101c08380270135005e7788f19002d004615e84dd03dd001e00e8073004a016400c839d00fa00b402883ef007600f4083802b00220c4c014808100f204c4003402d807600f408383f1073a00ac00883130796020c04087fb0ffa04c43f3879700f625cc04380fd00f22ec40c780628033009400e807300ba02341ce830300fa0fb401d803d0672041c0158011079602040988083003201ec3fd85751aae1f9c1b5818f005a1e74028402d8e5e1f2c3988078804b0074039839b008600e400e805900a601cc03c802d0056000402e8025009a0bf4046814919d1014e03e803d0672010c015803900020f9400e807300b214a400d80d500a206640998093042e038408b4043803a0e74039401d803a014c03e802b00a2010c01c803f007a019c04b406580ca021a033c731062607fa021c01d00560164021807900ce020403e8731079e06541f2802d01d20172033c07900fa019c1928001011a12ac03d80ff1afa271a033c07d00f21194255807b04ae1ad4110404380a6010c028401d80a60164028807d00ce00f4006808103ce0074026808f00ba0d743f4812f012f010c03c408f803a01340e18067007a0034040832301d600e4186808e80cf0f5c01f83fd08c5014e02c805300fa019c01c803b007a06441f785c9025201e404b80850dca057c003c00700f5025e03e819107de019c01c803b007a0ce452680938f6e1fac046836a80cf01f41cc803d067206441f78a4d0f6e1fac1b5808d0ef60604040405380b2026c029807d032201bc1f28a4d0f6e355c3f587fb00ce10241d083cf079a09341b58081009a01e412480c701260cfc1a280970119019e037806706160132033c06f00fa0be4180805d0446095c35a806702da0cfc03c4053813601bc01e83cb00fa0ce40c883e503d2172452680530f6a1edc6ab80790fc61db43f587fb06d607e404e82630dc902760ab815b02be020403d85bb16020a9c38a864d0099026e03e802b007200fc01e83cb149a355c3fd8082812b079c1e580ab03a1023e0ad80ab19562ea464240638aea100c031407f812a0142034c059012a00ca032c085062600ec01e83cb020e01a4040803100ca1fec40087ff0f2a1e9408e804305ee01fc03d808f015e0132047c20f00ba004c03e819505ad01fe0af80718a9e2c1a032c313007600f41f58034804f00ac1f5803b007a0e5403980270ff6355c18983cb020e08a443682a505ed011601d803c80870114021406187d60fd403840438062010a02fc6a108ea017a022c04503e5010e0308045007202540798233000206d403f809b00b201f4039803d09d60ce41e580650102079c0ad80b5010e008c2d8808f0f4e1eac10f8227009a1f9c3f787e500ba026416080430a121cd41b587150e26063c1db81f4813700e411983eb00fd019607986db05720502030c03f00ca00fc04a805900c200fc07981b5005a0172030c03f049e08cc083807f07d6011404a8059010201cc02682fd070e0184043804f00f501160d380450c9d00660c28f37003101162b681a71e5201142b385eb0b1212c463c40459e520384397839b072a25841d980450055026609f813480ff01bc03f4065817203cc049828d0db60ee40d781b300ca08e40dc409584661d7c015409386560c9c159857709d20cac19382b28123072404881c50396332a048cc5f038e3152041c3e502dd015e08c85cf0b6e059c0ba825f0c8d00562a7815f010500261cc8008801b003408882330071003600a800d08460444081805c802b015c088804d07320f6c0068147020e108c3fb8589057e0ecc00f85d307fa2a4c797811101ae2a2c5938085011a146c01e400d84660bdc0068393062e1e1c049809107b608742ea84f7002a080202bc11100ad024e119811100ae00e2048c39304660bdc00683fd07b606f411b8e95070236d200ac3fd15ea00546da405784de00c2025c40101b232e2014c081079e0f944938050804b0094014839b073a012c1c28057018e0f8409d8200804b0094014c39b0001009627280950286051406180b901de0a8c0144023804a021a000c0010045007e000801e811b000434c408b80022562044c0011395021e0008a40810300044cf407f800224e203ec001145901ee0008a4880f3000452740778002258a039c00112f101c600089f680df000451b8577000213a451b40698b6202b431d4061879e1ea4566405d8002282202cc00114a5012e015801b80361b3402582b280a7) (ReplayFast.packedGroup 5 0x18d650001000e270800180b2020c003839500e6001401c806f07d6019c01e805909d60034004800f0002023c36280030272002a007c01300a200d40b487fa80130014033803d007201bc02c84eb002601440008079012e005403d800904aa0264031400d800a00e402c8067007a01bc1f5801300a2003c039800d00f200240478096801b001401e808100e6056c01c84eb0002060c00b818904aa0264008804d00c6003200bc005007200040478caa801f001401c81ab00350026000800e800f00240034013800a01fc01c40058062020c01580310d9a001c1ca836700e60064028800500f9002e026830b00523352002c3930026002c00280430101002e034896700260134005803900c200ac01f83710ffa012401e805d012a0014040400b80d2013c0054013872a01a4005838f002600e410f805b002e007c015808100c200f40ad80230f2e1ff40478034802f0e3c065401380d2002c20080130d4a175443584dd1b6a03e406880d8802700ac1c7839500d2007c083800b08021754107801300c2020402f80451b6a008c0c787ab0f2e1e943fe81cd006a138c08a811b004900361c38086801701a40498107072600fc01e801700e601ec016800b0072057c006808117123cbc3d582f70f4a01c200bc6cd000e00fc03d803d002e00fc01c80370102018401c8089026200aa00bc1a500150036002800b807201443668027000d001600280650016008401f400b800a015400284d9003a00140328017001a0e7c200802f0b7a012c073862f00163a3c6a480cf075e036405880910b221d240aa838900ea0a42005c00500ca005c006839f080200bc02580e70072002c10c8773019e37ea005c005001610b40a7400b800a019400b800d073e1004017804b0b7a354c005803300a60cbc16d836e805f019401c800500823a3c050806b0a4d00760028d53001a019401c808d00ed005e0068243008d0016006801d0076005c2e785b7005e015c4398d49018202dc059800480770074006803b01aa00e200ec01d00ca01fc01f40658b6e173c2bb85e6809719f4019401d801a0e7c00e806500da00340838085009631c2042c107001a03346384041824e010466b821880db019403680cd009702f4025406d803e003400e808d020e01940df8084803b003404d801d00ca003401c806d019a3854052406d807201b4032401d80ca0074063821f0116018c04e408b818201b60068163073d0076006803900da0f8400e406d801a022a032c00d013e01946a8808b00da01946a8809f001a029405184c70c69029619a82648147028c2738cf8814735440068c7080db01946a8809f00da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24692 : (runProg 6 (evenMask 217) (s24692,get4 s24692 0) p24692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h62 h63 h64 h80 h84 h92 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z5566,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),Z6572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2508 113)⟩,⟨⟨Z141,Z4016,Z141,Z141⟩,⟨(R u93 Z1082 93),Z6004,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1870 100),(R (R Z6932 u16 16) u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z345 103),(R (R Z4616 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1206 20),Z6186,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),(R (R Z7432 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2888 u128 128)⟩,⟨⟨Z503,Z5060,Z503,Z503⟩,⟨Z1401,Z6374,Z1401,Z1401⟩,(R u45 Z2306 45),Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,(R (R Z5661 u62 62) u126 126),Z776,Z776⟩,⟨(R Z1734 u36 36),Z6616,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R (R Z6044 u16 16) u80 80),Z1128,Z1128⟩,⟨Z1970,(R (R Z7080 u16 16) u80 80),Z1970,Z1970⟩,Z2772⟩,⟨⟨(R Z377 u16 16),Z4799,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1235,Z6238,Z1235,Z1235⟩,⟨Z2185,Z7494,Z2185,Z2185⟩,(R u124 Z2975 124)⟩,⟨⟨Z542,(R (R Z5188 u62 62) u126 126),Z542,Z542⟩,⟨(R u29 Z1469 29),Z6418,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2326 109),Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z931 u84 84),(R (R Z5809 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6664,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2574⟩,⟨⟨Z284,Z4314,Z284,Z284⟩,⟨Z1149,Z6082,Z1149,Z1149⟩,⟨(R u103 Z2027 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z403 u80 80),Z4872,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,Z7624,Z2237,Z2237⟩,(R u124 Z3080 124)⟩,⟨⟨Z564,(R (R Z5305 u62 62) u126 126),Z564,Z564⟩,⟨(R u93 Z1495 93),Z6458,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z993 20),Z5966,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1854 100),(R (R Z6787 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u113 Z2612 113)⟩,⟨⟨Z300,(R (R Z4462 u62 62) u126 126),Z300,Z300⟩,⟨Z1184,Z6132,Z1184,Z1184⟩,⟨(R u103 (R u100 Z2061 100) 103),(R (R Z7406 u16 16) u80 80),(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,(R u64 Z2854 64)⟩,⟨⟨Z478,Z4984,Z478,Z478⟩,⟨Z1352,(R (R Z6328 u16 16) u80 80),Z1352,Z1352⟩,(R u124 Z2271 124),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u92 Z611 92),Z5477,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1534 93),Z6534,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2457 u16 16),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z722,(R (R Z5579 u62 62) u126 126),Z722,Z722⟩,⟨(R (R Z1627 u16 16) u28 28),Z6584,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u113 Z2512 113)⟩,⟨⟨Z172,Z4050,Z172,Z172⟩,⟨Z1096,Z6012,Z1096,Z1096⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z354,(R (R Z4668 u62 62) u126 126),Z354,Z354⟩,⟨Z1211,Z6200,Z1211,Z1211⟩,⟨(R u109 Z2121 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2892 u128 128)⟩,⟨⟨Z508,Z5096,Z508,Z508⟩,⟨Z1412,Z6386,Z1412,Z1412⟩,(R u109 Z2314 109),Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5696 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1749 100),Z6630,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u49 Z2529 49)⟩,⟨⟨Z255,Z4165,Z255,Z255⟩,⟨Z1135,Z6052,Z1135,Z1135⟩,⟨Z1974,(R (R Z7189 u16 16) u80 80),Z1974,Z1974⟩,(R Z2781 u126 126)⟩,⟨⟨Z382,Z4808,Z382,Z382⟩,⟨Z1242,Z6248,Z1242,Z1242⟩,⟨Z2189,Z7506,Z2189,Z2189⟩,(R u124 Z2988 124)⟩,⟨⟨Z547,(R (R Z5233 u62 62) u126 126),Z547,Z547⟩,⟨(R u29 Z1477 29),Z6426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2331 45),Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z5845 u62 62) u126 126),Z936,Z936⟩,⟨(R u100 Z1799 100),Z6680,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u49 Z2578 49)⟩,⟨⟨Z288,Z4326,Z288,Z288⟩,⟨Z1158,Z6090,Z1158,Z1158⟩,⟨Z2044,(R (R Z7299 u16 16) u80 80),Z2044,Z2044⟩,(R u103 Z2832 103)⟩,⟨⟨(R u1 Z408 1),Z4894,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z6300 u16 16) u80 80),Z1307,Z1307⟩,Z2241,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z574,Z5425,Z574,Z574⟩,⟨(R u93 Z1499 93),Z6466,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3509⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3850,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),Z5977,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1858 100),Z6793,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u113 Z2616 113)⟩,⟨⟨Z328,(R (R Z4508 u62 62) u126 126),Z328,Z328⟩,⟨Z1192,Z6146,Z1192,Z1192⟩,⟨(R u103 Z2065 103),(R (R Z7411 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2859⟩,⟨⟨Z485,(R (R Z5000 u62 62) u126 126),Z485,Z485⟩,⟨Z1380,(R (R Z6336 u16 16) u80 80),Z1380,Z1380⟩,(R u124 (R u100 Z2276 100) 124),Z3319⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5499,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z6542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2485 u80 80) u128 128),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R (R Z5606 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6596,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u100 Z180 100),Z4088,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1114,Z6020,Z1114,Z1114⟩,⟨Z1931,(R (R Z6944 u16 16) u80 80),Z1931,Z1931⟩,(R Z2755 u62 62)⟩,⟨⟨Z360,(R (R Z4704 u62 62) u126 126),Z360,Z360⟩,⟨Z1215,Z6210,Z1215,Z1215⟩,⟨Z2151,(R (R Z7468 u16 16) u80 80),Z2151,Z2151⟩,(R u113 Z2939 113)⟩,⟨⟨Z518,(R (R Z5125 u62 62) u126 126),Z518,Z518⟩,⟨(R u92 Z1445 92),Z6401,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u109 Z2318 109),Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1753 100),Z6640,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2551 113)⟩,⟨⟨Z267,Z4194,Z267,Z267⟩,⟨Z1140,Z6064,Z1140,Z1140⟩,⟨(R u103 Z2010 103),(R (R Z7195 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2785 u126 126)⟩,⟨⟨Z389,Z4821,Z389,Z389⟩,⟨(R Z1250 u84 84),Z6262,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2199,Z7552,Z2199,Z2199⟩,(R u63 Z3018 63)⟩,⟨⟨Z555,Z5263,Z555,Z555⟩,⟨(R u93 Z1486 93),Z6434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2338 45),Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z5858 u62 62) u126 126),Z980,Z980⟩,⟨(R u100 Z1845 100),(R (R Z6733 u16 16) u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u49 Z2588 49)⟩,⟨⟨Z292,Z4348,Z292,Z292⟩,⟨Z1170,(R (R Z6110 u16 16) u80 80),Z1170,Z1170⟩,⟨(R (R Z2051 u36 36) u39 39),Z7313,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,Z2843⟩,⟨⟨(R u65 Z446 65),(R (R Z4935 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1328 u28 28),(R (R Z6312 u16 16) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,Z2249,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5438,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z6474,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u20 Z1010 20) u28 28),Z5984,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨(R u100 Z1862 100),Z6806,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u124 Z2659 124)⟩,⟨⟨Z334,(R (R Z4548 u62 62) u126 126),Z334,Z334⟩,⟨Z1197,Z6156,Z1197,Z1197⟩,⟨(R u100 Z2069 100),(R (R Z7419 u16 16) u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2870⟩,⟨⟨Z491,Z5037,Z491,Z491⟩,⟨(R Z1384 u28 28),(R (R Z6344 u16 16) u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u124 (R u100 Z2282 100) 124),Z3326⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5521,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6550,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2491 49),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R (R Z5641 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2521 113)⟩,⟨⟨Z194,(R (R Z4114 u62 62) u126 126),Z194,Z194⟩,⟨Z1119,Z6032,Z1119,Z1119⟩,⟨Z1940,Z7011,Z1940,Z1940⟩,(R Z2760 u62 62)⟩,⟨⟨Z369,Z4745,Z369,Z369⟩,⟨Z1221,Z6222,Z1221,Z1221⟩,⟨Z2158,(R (R Z7481 u16 16) u80 80),Z2158,Z2158⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z531,(R (R Z5163 u62 62) u126 126),Z531,Z531⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6410,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R u109 Z2322 109),Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5748 u62 62) u126 126),Z926,Z926⟩,⟨Z1763,Z6654,Z1763,Z1763⟩,(R u113 Z2555 113)⟩,⟨⟨Z276,Z4229,Z276,Z276⟩,⟨Z1145,Z6072,Z1145,Z1145⟩,⟨(R u103 Z2022 103),Z7210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 Z2805 63)⟩,⟨⟨Z398,Z4854,Z398,Z398⟩,⟨(R u29 Z1255 29),Z6278,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,Z7572,Z2229,Z2229⟩,(R u124 Z3033 124)⟩,⟨⟨Z560,Z5292,Z560,Z560⟩,⟨(R u93 Z1490 93),Z6442,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2360 109),Z3464⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z986 u84 84),Z5958,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1849 100),(R (R Z6780 u16 16) u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u113 Z2602 113)⟩,⟨⟨Z296,(R (R Z4364 u62 62) u126 126),Z296,Z296⟩,⟨Z1179,Z6120,Z1179,Z1179⟩,⟨(R u103 (R u100 Z2057 100) 103),(R (R Z7402 u16 16) u80 80),(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,Z2850⟩,⟨⟨Z460,Z4961,Z460,Z460⟩,⟨(R u92 Z1344 92),(R (R Z6320 u16 16) u80 80),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R (R Z2267 u36 36) u60 60),(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u92 Z594 92),Z5459,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1528 93),Z6482,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2440,Z3536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),Z5996,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1866 100),Z6823,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u100 Z2666 100)⟩,⟨⟨(R u103 Z341 103),Z4600,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1201,(R (R Z6174 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u100 Z2074 100),(R (R Z7426 u16 16) u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2879⟩,⟨⟨Z498,(R (R Z5049 u62 62) u126 126),Z498,Z498⟩,⟨(R u92 Z1394 92),Z6354,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u124 Z2287 124),Z3335⟩,⟨⟨(R Z694 u16 16),(R (R Z5540 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),Z6558,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2499 49),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),(R (R Z5570 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),Z6576,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u20 Z147 20),Z4036,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u93 Z1083 93),Z6006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u103 Z346 103),Z4649,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1207 20),Z6188,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2110 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2889⟩,⟨⟨Z504,Z5061,Z504,Z504⟩,⟨Z1402,Z6378,Z1402,Z1402⟩,(R u45 Z2308 45),Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5678 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1735 u36 36),Z6620,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z233 65),Z4142,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,Z6046,Z1132,Z1132⟩,⟨Z1971,Z7090,Z1971,Z1971⟩,Z2773⟩,⟨⟨(R Z378 u16 16),Z4802,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1236,Z6242,Z1236,Z1236⟩,⟨Z2186,Z7496,Z2186,Z2186⟩,(R u124 Z2976 124)⟩,⟨⟨Z543,Z5217,Z543,Z543⟩,⟨(R u29 Z1470 29),Z6420,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2328 109),Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u84 84),(R (R Z5812 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1789 u36 36),Z6666,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2575⟩,⟨⟨Z285,Z4316,Z285,Z285⟩,⟨Z1152,Z6084,Z1152,Z1152⟩,⟨(R u103 Z2028 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2820⟩,⟨⟨(R Z404 u80 80),(R (R Z4874 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1293 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2238,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z565,(R (R Z5308 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1496 93),Z6460,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2386 45),Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z995 20),(R (R Z5970 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1855 100),(R (R Z6788 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u113 Z2613 113)⟩,⟨⟨Z308,Z4490,Z308,Z308⟩,⟨Z1186,Z6136,Z1186,Z1186⟩,⟨(R u103 (R u100 Z2062 100) 103),(R (R Z7407 u16 16) u80 80),(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,Z2856⟩,⟨⟨Z481,Z4986,Z481,Z481⟩,⟨Z1353,(R (R Z6330 u16 16) u80 80),Z1353,Z1353⟩,Z2272,(R u64 Z3284 64)⟩,⟨⟨(R Z613 u80 80),(R (R Z5479 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1552 u126 126),Z6536,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R Z2482 u128 128),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,(R (R Z5582 u62 62) u126 126),Z724,Z724⟩,⟨(R u92 Z1637 92),Z6586,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u100 Z174 100),Z4062,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1107,Z6014,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6938 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2731⟩,⟨⟨Z356,Z4680,Z356,Z356⟩,⟨(R u20 Z1212 20),Z6204,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2122 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z509,(R (R Z5100 u62 62) u126 126),Z509,Z509⟩,⟨(R u92 Z1440 92),Z6390,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u109 Z2315 109),Z3382⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z5698,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1750 100),Z6632,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u49 Z2530 49)⟩,⟨⟨Z261,Z4176,Z261,Z261⟩,⟨Z1137,Z6054,Z1137,Z1137⟩,⟨Z1975,(R (R Z7190 u16 16) u80 80),Z1975,Z1975⟩,(R Z2782 u126 126)⟩,⟨⟨Z383,(R (R Z4811 u62 62) u126 126),Z383,Z383⟩,⟨Z1243,Z6254,Z1243,Z1243⟩,⟨Z2193,Z7533,Z2193,Z2193⟩,Z2992⟩,⟨⟨Z548,(R (R Z5245 u62 62) u126 126),Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),Z6428,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2333 45),Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z941 20),(R (R Z5848 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1800 100),Z6694,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u49 Z2579 49)⟩,⟨⟨Z289,Z4334,Z289,Z289⟩,⟨Z1164,Z6092,Z1164,Z1164⟩,⟨Z2045,(R (R Z7300 u16 16) u80 80),Z2045,Z2045⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4896 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z6302 u16 16) u80 80),Z1315,Z1315⟩,Z2242,(R u124 Z3092 124)⟩,⟨⟨Z580,Z5426,Z580,Z580⟩,⟨(R u29 Z1501 29),Z6468,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2409 109),Z3510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),Z5978,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u100 Z1859 100),Z6794,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z330 103),Z4528,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,Z6148,Z1193,Z1193⟩,⟨(R u103 Z2066 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u64 Z2860 64)⟩,⟨⟨Z486,(R (R Z5010 u62 62) u126 126),Z486,Z486⟩,⟨(R Z1381 u28 28),(R (R Z6338 u16 16) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u100 Z2277 100),Z3320⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5501 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6544,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R Z2486 u80 80) u128 128),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),(R (R Z5623 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u100 Z182 100),Z4094,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1116,Z6022,Z1116,Z1116⟩,⟨Z1936,Z6946,Z1936,Z1936⟩,(R Z2756 u62 62)⟩,⟨⟨Z363,(R (R Z4714 u62 62) u126 126),Z363,Z363⟩,⟨(R u20 Z1218 20),Z6212,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2152,(R (R Z7472 u16 16) u80 80),Z2152,Z2152⟩,Z2942⟩,⟨⟨Z519,(R (R Z5136 u62 62) u126 126),Z519,Z519⟩,⟨(R u124 (R u92 Z1446 92) 124),Z6402,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,(R u109 Z2319 109),Z3394⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R (R Z5736 u62 62) u126 126),Z883,Z883⟩,⟨(R u100 Z1754 100),Z6642,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u113 Z2552 113)⟩,⟨⟨Z269,Z4198,Z269,Z269⟩,⟨Z1142,Z6066,Z1142,Z1142⟩,⟨(R u103 Z2013 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2786 u126 126)⟩,⟨⟨Z391,(R (R Z4824 u62 62) u126 126),Z391,Z391⟩,⟨(R Z1252 u84 84),Z6264,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2209,Z7553,Z2209,Z2209⟩,(R Z3023 u60 60)⟩,⟨⟨Z556,(R (R Z5266 u62 62) u126 126),Z556,Z556⟩,⟨(R u93 Z1487 93),Z6436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2356 109),Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u84 84),(R (R Z5864 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1846 100),(R (R Z6749 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u49 Z2589 49)⟩,⟨⟨Z293,Z4354,Z293,Z293⟩,⟨Z1172,(R (R Z6112 u16 16) u80 80),Z1172,Z1172⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R Z7398 u16 16) u80 80),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,Z2844⟩,⟨⟨(R u65 Z447 65),Z4957,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u28 28),(R (R Z6314 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,Z2255,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5439,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1506 29),Z6476,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2421 109),Z3530⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u20 Z1014 20) u28 28),Z5990,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨(R u100 Z1863 100),Z6811,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u100 Z2660 100)⟩,⟨⟨(R u103 Z335 103),Z4593,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1198,Z6158,Z1198,Z1198⟩,⟨Z2070,(R (R Z7421 u16 16) u80 80),Z2070,Z2070⟩,Z2872⟩,⟨⟨Z492,Z5038,Z492,Z492⟩,⟨(R Z1385 u28 28),Z6349,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u100 Z2283 100),Z3327⟩,⟨⟨Z671,Z5526,Z671,Z671⟩,⟨(R u29 Z1567 29),Z6552,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2492 49),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),(R (R Z5645 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6610,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2522⟩,⟨⟨(R u1 Z195 1),(R (R Z4116 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z6034,Z1121,Z1121⟩,⟨Z1943,(R (R Z7068 u16 16) u80 80),Z1943,Z1943⟩,Z2763⟩,⟨⟨Z372,(R (R Z4749 u62 62) u126 126),Z372,Z372⟩,⟨Z1229,Z6224,Z1229,Z1229⟩,⟨Z2159,(R (R Z7484 u16 16) u80 80),Z2159,Z2159⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z536,(R (R Z5176 u62 62) u126 126),Z536,Z536⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6412,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u109 Z2323 109),Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z5798,Z927,Z927⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,(R u113 Z2556 113)⟩,⟨⟨Z277,Z4240,Z277,Z277⟩,⟨Z1146,Z6074,Z1146,Z1146⟩,⟨(R u103 Z2024 103),Z7212,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R Z400 u80 80),(R (R Z4857 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1281 93),Z6282,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,Z7592,Z2232,Z2232⟩,(R u124 Z3034 124)⟩,⟨⟨Z561,(R (R Z5296 u62 62) u126 126),Z561,Z561⟩,⟨(R u93 Z1491 93),Z6444,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2362 109),Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z5960,Z988,Z988⟩,⟨(R u100 Z1850 100),(R (R Z6781 u16 16) u80 80),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u113 Z2603 113)⟩,⟨⟨Z297,(R (R Z4414 u62 62) u126 126),Z297,Z297⟩,⟨Z1180,Z6122,Z1180,Z1180⟩,⟨(R u103 Z2058 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u64 Z2851 64)⟩,⟨⟨Z471,(R (R Z4964 u62 62) u126 126),Z471,Z471⟩,⟨(R u92 Z1347 92),(R (R Z6322 u16 16) u80 80),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R (R Z2268 u36 36) u60 60),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u92 Z599 92),(R (R Z5462 u62 62) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1529 93),Z6484,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u64 Z2447 64),Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5998,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1867 100),Z6863,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u124 (R u100 Z2668 100) 124)⟩,⟨⟨(R u103 Z342 103),Z4605,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1202 20),Z6178,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u100 Z2075 100),(R (R Z7427 u16 16) u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2882⟩,⟨⟨Z499,(R (R Z5052 u62 62) u126 126),Z499,Z499⟩,⟨(R u92 Z1395 92),Z6362,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u124 (R u100 Z2288 100) 124),Z3337⟩,⟨⟨(R Z695 u16 16),Z5552,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z6560,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2505 49),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R (R Z5575 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1604 u127 127),Z6578,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u20 Z158 20),(R (R Z4042 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1091,Z6008,Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R (R Z6934 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z347,Z4652,Z347,Z347⟩,⟨(R u20 Z1208 20),Z6194,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2115 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2890 u128 128)⟩,⟨⟨Z506,(R (R Z5071 u62 62) u126 126),Z506,Z506⟩,⟨Z1404,Z6382,Z1404,Z1404⟩,(R (R u45 Z2312 45) u61 61),Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5691 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1736 u36 36),Z6622,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2527 49)⟩,⟨⟨Z244,Z4148,Z244,Z244⟩,⟨Z1133,Z6049,Z1133,Z1133⟩,⟨Z1972,(R (R Z7173 u16 16) u80 80),Z1972,Z1972⟩,Z2776⟩,⟨⟨(R Z379 u16 16),Z4804,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1237,Z6244,Z1237,Z1237⟩,⟨Z2187,Z7503,Z2187,Z2187⟩,(R u124 Z2986 124)⟩,⟨⟨Z544,(R (R Z5220 u62 62) u126 126),Z544,Z544⟩,⟨(R u29 Z1473 29),Z6422,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2329,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u84 84),Z5839,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6674,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u49 Z2576 49)⟩,⟨⟨Z286,Z4318,Z286,Z286⟩,⟨Z1154,Z6086,Z1154,Z1154⟩,⟨(R u103 Z2029 103),(R (R Z7295 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z405 u80 80),(R (R Z4887 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1299 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2239,(R u124 Z3086 124)⟩,⟨⟨Z567,Z5420,Z567,Z567⟩,⟨(R u93 Z1497 93),Z6462,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z996 20),(R (R Z5972 u16 16) u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1856 100),(R (R Z6789 u16 16) u80 80),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z322 u39 39),Z4492,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1187,Z6142,Z1187,Z1187⟩,⟨(R u103 (R u100 Z2063 100) 103),(R (R Z7408 u16 16) u80 80),(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,(R u64 Z2857 64)⟩,⟨⟨Z482,(R (R Z4989 u62 62) u126 126),Z482,Z482⟩,⟨Z1358,(R (R Z6332 u16 16) u80 80),Z1358,Z1358⟩,(R u124 Z2274 124),Z3317⟩,⟨⟨Z618,(R (R Z5492 u62 62) u126 126),Z618,Z618⟩,⟨(R u29 Z1554 29),Z6538,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2483 u80 80),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z741,(R (R Z5596 u62 62) u126 126),Z741,Z741⟩,⟨(R u92 Z1643 92),Z6588,(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u100 Z176 100),Z4080,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1108,Z6016,Z1108,Z1108⟩,⟨Z1924,(R (R Z6940 u16 16) u80 80),Z1924,Z1924⟩,Z2734⟩,⟨⟨Z357,(R (R Z4686 u62 62) u126 126),Z357,Z357⟩,⟨(R u20 Z1213 20),Z6206,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2136,(R (R Z7463 u16 16) u80 80),Z2136,Z2136⟩,(R u113 Z2933 113)⟩,⟨⟨Z511,Z5106,Z511,Z511⟩,⟨(R u92 Z1442 92),Z6393,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u109 Z2316 109),Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5700 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1751 100),Z6636,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u49 Z2532 49)⟩,⟨⟨Z262,(R (R Z4182 u62 62) u126 126),Z262,Z262⟩,⟨Z1138,Z6056,Z1138,Z1138⟩,⟨Z1976,(R (R Z7192 u16 16) u80 80),Z1976,Z1976⟩,Z2783⟩,⟨⟨Z385,Z4815,Z385,Z385⟩,⟨Z1247,Z6256,Z1247,Z1247⟩,⟨Z2197,Z7534,Z2197,Z2197⟩,(R Z2997 u126 126)⟩,⟨⟨Z550,Z5253,Z550,Z550⟩,⟨(R u93 Z1484 93),Z6430,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2334 45),Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,Z5853,Z962,Z962⟩,⟨(R u103 Z1808 103),(R (R Z6716 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2586 49)⟩,⟨⟨Z290,Z4336,Z290,Z290⟩,⟨Z1167,Z6094,Z1167,Z1167⟩,⟨Z2046,(R (R Z7305 u16 16) u80 80),Z2046,Z2046⟩,Z2840⟩,⟨⟨(R u65 Z440 65),(R (R Z4899 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R (R Z6304 u16 16) u80 80),Z1316,Z1316⟩,Z2243,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5429 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1502 29),Z6470,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),Z5980,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1860 100),Z6799,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2628⟩,⟨⟨Z331,Z4532,Z331,Z331⟩,⟨Z1195,Z6152,Z1195,Z1195⟩,⟨(R u100 Z2067 100),(R (R Z7416 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2867⟩,⟨⟨Z488,(R (R Z5027 u62 62) u126 126),Z488,Z488⟩,⟨(R Z1382 u28 28),(R (R Z6340 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u124 Z2278 124),Z3323⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5504 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z6546,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2487 u80 80) u128 128),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),Z5634,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u100 Z185 100),Z4096,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1117,Z6024,Z1117,Z1117⟩,⟨Z1937,Z6953,Z1937,Z1937⟩,Z2757⟩,⟨⟨Z365,(R (R Z4716 u62 62) u126 126),Z365,Z365⟩,⟨(R u20 Z1219 20),Z6216,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2156,(R (R Z7474 u16 16) u80 80),Z2156,Z2156⟩,Z2946⟩,⟨⟨Z522,(R (R Z5146 u62 62) u126 126),Z522,Z522⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6404,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u109 Z2320 109),Z3395⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z894 20),(R (R Z5741 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1755,Z6644,Z1755,Z1755⟩,(R u113 Z2553 113)⟩,⟨⟨Z270,Z4206,Z270,Z270⟩,⟨Z1143,Z6068,Z1143,Z1143⟩,⟨(R u103 Z2016 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2787⟩,⟨⟨Z392,(R (R Z4836 u62 62) u126 126),Z392,Z392⟩,⟨(R Z1253 u84 84),Z6266,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2212,Z7558,Z2212,Z2212⟩,(R u124 Z3028 124)⟩,⟨⟨Z557,Z5280,Z557,Z557⟩,⟨(R u93 Z1488 93),Z6438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2357 109),Z3462⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R Z984 u84 84),Z5954,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1847 100),(R (R Z6764 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u49 Z2590 49)⟩,⟨⟨Z294,Z4356,Z294,Z294⟩,⟨Z1173,Z6114,Z1173,Z1173⟩,⟨(R (R Z2053 u36 36) u39 39),(R (R Z7399 u16 16) u80 80),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,Z2846⟩,⟨⟨Z455,Z4959,Z455,Z455⟩,⟨(R Z1330 u28 28),(R (R Z6316 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R (R Z2263 u36 36) u60 60),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5441 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1508 29),Z6478,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u20 Z1015 20) u28 28),Z5992,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R u100 Z1864 100),Z6813,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u124 (R u100 Z2662 100) 124)⟩,⟨⟨(R u103 Z336 103),Z4594,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1199,Z6170,Z1199,Z1199⟩,⟨Z2072,(R (R Z7424 u16 16) u80 80),Z2072,Z2072⟩,Z2873⟩,⟨⟨Z496,(R (R Z5040 u62 62) u126 126),Z496,Z496⟩,⟨(R u92 Z1388 92),Z6350,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u124 Z2284 124),Z3328⟩,⟨⟨(R Z692 u16 16),Z5527,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6554,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2495 49),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R (R Z5648 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,Z6612,Z1712,Z1712⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1122,Z6038,Z1122,Z1122⟩,⟨Z1966,(R (R Z7069 u16 16) u80 80),Z1966,Z1966⟩,Z2764⟩,⟨⟨(R Z374 u16 16),(R (R Z4766 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1230,Z6226,Z1230,Z1230⟩,⟨Z2183,(R (R Z7486 u16 16) u80 80),Z2183,Z2183⟩,(R Z2970 u60 60)⟩,⟨⟨Z539,(R (R Z5181 u62 62) u126 126),Z539,Z539⟩,⟨(R u124 (R u92 Z1458 92) 124),Z6414,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R u109 Z2324 109),Z3422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R (R Z5800 u62 62) u126 126),Z928,Z928⟩,⟨(R (R Z1786 u36 36) u39 39),Z6658,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R u113 Z2557 113)⟩,⟨⟨Z281,(R (R Z4246 u62 62) u126 126),Z281,Z281⟩,⟨Z1147,Z6078,Z1147,Z1147⟩,⟨(R u103 Z2025 103),Z7213,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z401 u80 80),Z4869,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z6284,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,Z7612,Z2235,Z2235⟩,(R u124 Z3035 124)⟩,⟨⟨Z562,(R (R Z5301 u62 62) u126 126),Z562,Z562⟩,⟨(R u93 Z1492 93),Z6454,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2364 109),Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z990 20),Z5962,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1851 100),(R (R Z6785 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u113 Z2604 113)⟩,⟨⟨Z298,(R (R Z4416 u62 62) u126 126),Z298,Z298⟩,⟨Z1181,Z6124,Z1181,Z1181⟩,⟨(R u103 Z2059 103),(R (R Z7404 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2852⟩,⟨⟨Z472,Z4970,Z472,Z472⟩,⟨(R u92 Z1348 92),(R (R Z6324 u16 16) u80 80),(R u92 Z1348 92),(R u92 Z1348 92)⟩,Z2269,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z600,Z5474,Z600,Z600⟩,⟨(R u93 Z1531 93),Z6486,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u64 Z2449 64),Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z6000,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1868 100),Z6869,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u124 (R u100 Z2671 100) 124)⟩,⟨⟨Z343,Z4608,Z343,Z343⟩,⟨Z1203,Z6182,Z1203,Z1203⟩,⟨Z2076,(R (R Z7428 u16 16) u80 80),Z2076,Z2076⟩,Z2885⟩,⟨⟨Z500,Z5058,Z500,Z500⟩,⟨(R u92 Z1396 92),Z6366,(R u92 Z1396 92),(R u92 Z1396 92)⟩,(R u45 Z2297 45),Z3351⟩,⟨⟨Z696,Z5553,Z696,Z696⟩,⟨(R u93 Z1582 93),Z6562,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2506 113),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z721 u80 80),Z5577,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z6580,Z1606,Z1606⟩,(R u113 Z2511 113)⟩,⟨⟨(R Z163 u36 36),(R (R Z4044 u62 62) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1095,Z6010,Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R (R Z6936 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z353,(R (R Z4666 u62 62) u126 126),Z353,Z353⟩,⟨Z1209,Z6198,Z1209,Z1209⟩,⟨(R u109 Z2116 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2891 u128 128)⟩,⟨⟨Z507,Z5093,Z507,Z507⟩,⟨Z1406,Z6385,Z1406,Z1406⟩,(R u109 Z2313 109),Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5694,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z6624,Z1737,Z1737⟩,(R u49 Z2528 49)⟩,⟨⟨Z247,Z4154,Z247,Z247⟩,⟨Z1134,Z6050,Z1134,Z1134⟩,⟨Z1973,(R (R Z7188 u16 16) u80 80),Z1973,Z1973⟩,Z2779⟩,⟨⟨Z380,Z4807,Z380,Z380⟩,⟨Z1241,Z6246,Z1241,Z1241⟩,⟨Z2188,Z7505,Z2188,Z2188⟩,(R u124 Z2987 124)⟩,⟨⟨Z545,Z5230,Z545,Z545⟩,⟨(R u29 Z1474 29),Z6424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2330 45),Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R (R Z5841 u62 62) u126 126),Z934,Z934⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6676,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R u49 Z2577 49)⟩,⟨⟨Z287,Z4322,Z287,Z287⟩,⟨Z1155,Z6088,Z1155,Z1155⟩,⟨Z2030,(R (R Z7298 u16 16) u80 80),Z2030,Z2030⟩,(R u103 Z2829 103)⟩,⟨⟨Z406,(R (R Z4892 u62 62) u126 126),Z406,Z406⟩,⟨Z1304,(R (R Z6298 u16 16) u80 80),Z1304,Z1304⟩,Z2240,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z569,Z5422,Z569,Z569⟩,⟨(R u93 Z1498 93),Z6464,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2395 45),Z3508⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z999 20),Z5974,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1857 100),(R (R Z6791 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z4506 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1191,Z6144,Z1191,Z1191⟩,⟨(R u103 Z2064 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u64 Z2858 64)⟩,⟨⟨Z483,Z4996,Z483,Z483⟩,⟨Z1360,(R (R Z6334 u16 16) u80 80),Z1360,Z1360⟩,Z2275,Z3318⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5497 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z6540,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2484 u80 80) u128 128),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z745 u16 16),Z5603,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6592,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2515 113)⟩,⟨⟨Z178,Z4086,Z178,Z178⟩,⟨Z1111,Z6018,Z1111,Z1111⟩,⟨Z1925,(R (R Z6941 u16 16) u80 80),Z1925,Z1925⟩,Z2750⟩,⟨⟨Z359,(R (R Z4702 u62 62) u126 126),Z359,Z359⟩,⟨(R u20 Z1214 20),Z6208,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2150,(R (R Z7466 u16 16) u80 80),Z2150,Z2150⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,(R (R Z5113 u62 62) u126 126),Z512,Z512⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6394,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u109 Z2317 109),Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5703 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1752 100),Z6638,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u113 Z2549 113)⟩,⟨⟨Z263,(R (R Z4184 u62 62) u126 126),Z263,Z263⟩,⟨Z1139,Z6062,Z1139,Z1139⟩,⟨(R u103 Z2009 103),(R (R Z7194 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2784 u126 126)⟩,⟨⟨Z386,Z4817,Z386,Z386⟩,⟨(R Z1248 u84 84),Z6258,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2198,Z7546,Z2198,Z2198⟩,Z2999⟩,⟨⟨Z551,(R (R Z5256 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1485 93),Z6432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2336 45),Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R (R Z5855 u62 62) u126 126),Z979,Z979⟩,⟨(R u103 Z1809 103),Z6717,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2587 49)⟩,⟨⟨Z291,Z4345,Z291,Z291⟩,⟨Z1169,Z6102,Z1169,Z1169⟩,⟨Z2050,Z7308,Z2050,Z2050⟩,Z2841⟩,⟨⟨(R u65 Z441 65),(R (R Z4919 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,(R (R Z6310 u16 16) u80 80),Z1327,Z1327⟩,Z2246,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R Z587 u16 16),Z5436,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z6472,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2412 109),Z3527⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1008 20),Z5982,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1861 100),Z6801,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R (R Z2649 u36 36) u60 60)⟩,⟨⟨(R u103 Z333 103),(R (R Z4546 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,Z6154,Z1196,Z1196⟩,⟨(R u100 Z2068 100),(R (R Z7417 u16 16) u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2869⟩,⟨⟨Z489,Z5036,Z489,Z489⟩,⟨(R Z1383 u28 28),(R (R Z6342 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u124 Z2280 124),Z3324⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5519 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z6548,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2490 49),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z750,(R (R Z5636 u62 62) u126 126),Z750,Z750⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z188 u84 84),Z4108,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1118,Z6030,Z1118,Z1118⟩,⟨Z1938,Z6966,Z1938,Z1938⟩,(R Z2758 u62 62)⟩,⟨⟨Z366,Z4744,Z366,Z366⟩,⟨(R u20 Z1220 20),Z6218,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2157,(R (R Z7477 u16 16) u80 80),Z2157,Z2157⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z524,Z5161,Z524,Z524⟩,⟨(R u92 Z1451 92),Z6409,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u109 Z2321 109),Z3397⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R (R Z5745 u62 62) u126 126),Z908,Z908⟩,⟨Z1756,Z6648,Z1756,Z1756⟩,(R u113 Z2554 113)⟩,⟨⟨Z275,Z4212,Z275,Z275⟩,⟨Z1144,Z6070,Z1144,Z1144⟩,⟨(R u103 Z2021 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 Z2796 63)⟩,⟨⟨Z395,(R (R Z4847 u62 62) u126 126),Z395,Z395⟩,⟨Z1254,Z6270,Z1254,Z1254⟩,⟨Z2214,Z7571,Z2214,Z2214⟩,(R u124 Z3029 124)⟩,⟨⟨Z559,(R (R Z5283 u62 62) u126 126),Z559,Z559⟩,⟨(R u93 Z1489 93),Z6440,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2359 109),Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z985 u84 84),Z5956,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1848 100),(R (R Z6779 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u49 Z2591 49)⟩,⟨⟨Z295,(R (R Z4362 u62 62) u126 126),Z295,Z295⟩,⟨Z1175,Z6118,Z1175,Z1175⟩,⟨(R (R Z2055 u36 36) u39 39),(R (R Z7401 u16 16) u80 80),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,Z2847⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨(R u92 Z1335 92),(R (R Z6318 u16 16) u80 80),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R (R Z2266 u36 36) u60 60),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z593,(R (R Z5452 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1527 93),Z6480,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2435,Z3533⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5994,Z1042,Z1042⟩,⟨(R u100 Z1865 100),Z6822,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u124 Z2665 124)⟩,⟨⟨Z340,Z4596,Z340,Z340⟩,⟨Z1200,Z6172,Z1200,Z1200⟩,⟨(R u100 Z2073 100),(R (R Z7425 u16 16) u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2878⟩,⟨⟨Z497,(R (R Z5045 u62 62) u126 126),Z497,Z497⟩,⟨(R u92 Z1391 92),Z6353,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u124 (R u100 Z2285 100) 124),Z3333⟩,⟨⟨(R Z693 u16 16),Z5537,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6556,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2496 49),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z5658,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1733 u36 36),Z6614,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R (R Z6042 u16 16) u80 80),Z1124,Z1124⟩,⟨Z1969,(R (R Z7074 u16 16) u80 80),Z1969,Z1969⟩,Z2770⟩,⟨⟨(R Z375 u16 16),(R (R Z4782 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1231,(R (R Z6234 u16 16) u80 80),Z1231,Z1231⟩,⟨Z2184,Z7489,Z2184,Z2184⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z541,(R (R Z5185 u62 62) u126 126),Z541,Z541⟩,⟨(R u92 (R Z1460 u84 84) 92),Z6416,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,(R u109 Z2325 109),Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),(R (R Z5805 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6660,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u113 Z2558 113)⟩,⟨⟨Z282,(R (R Z4248 u62 62) u126 126),Z282,Z282⟩,⟨Z1148,Z6080,Z1148,Z1148⟩,⟨(R u103 Z2026 103),Z7222,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2817⟩,⟨⟨Z402,Z4870,Z402,Z402⟩,⟨(R u93 Z1287 93),Z6286,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,Z7618,Z2236,Z2236⟩,(R Z3051 u127 127)⟩,⟨⟨Z563,Z5303,Z563,Z563⟩,⟨(R u93 Z1494 93),Z6456,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2383 45),Z3489⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z992 20),Z5964,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1853 100),(R (R Z6786 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u113 Z2605 113)⟩,⟨⟨Z299,Z4434,Z299,Z299⟩,⟨Z1182,Z6130,Z1182,Z1182⟩,⟨(R u103 Z2060 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2853⟩,⟨⟨Z475,(R (R Z4977 u62 62) u126 126),Z475,Z475⟩,⟨(R u92 Z1349 92),(R (R Z6326 u16 16) u80 80),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u100 Z2270 100),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u92 Z605 92),Z5475,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1532 93),Z6488,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u64 Z2452 64),Z3542⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨(R u93 Z1077 93),Z6002,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1869 100),(R (R Z6886 u16 16) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2681⟩,⟨⟨(R u103 Z344 103),(R (R Z4614 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1204,Z6184,Z1204,Z1204⟩,⟨Z2083,(R (R Z7429 u16 16) u80 80),Z2083,Z2083⟩,(R Z2887 u128 128)⟩,⟨⟨Z502,Z5059,Z502,Z502⟩,⟨Z1400,Z6368,Z1400,Z1400⟩,(R u45 Z2299 45),Z3352⟩,⟨⟨Z714,Z5555,Z714,Z714⟩,⟨(R u93 Z1590 93),Z6564,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2507 113),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24692 ok24692)
