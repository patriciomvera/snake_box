import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s10390 : Store4 := (node (node (node (node (node (lf 1106053) (lf 8523341879) (lf 116558836432926) (lf 1106053)) (node (lf 46731190542357) (lf 1826975) (lf 16845930564) (lf 46731190542357)) (node (lf 125906229502117) (lf 8523800679) (lf 125906229502117) (lf 125906229502117)) (node (lf 9002839869819446395028) (lf 85772107743256) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 2617434119) (lf 1153027620231151800) (lf 105564659515436) (lf 2617434119)) (node (lf 2080579607) (lf 15369543845) (lf 1130511269750145062) (lf 2080579607)) (node (lf 15772000427) (lf 17248985305) (lf 15772000427) (lf 15772000427)) (node (lf 35737953542169) (lf 7084369463003828371480) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 10201669764) (lf 1958087) (lf 10402988040) (lf 10201669764)) (node (lf 31337759301641) (lf 15638249700) (lf 138003206422598) (lf 31337759301641)) (node (lf 7449468967) (lf 9445881521099197104318) (lf 7449468967) (lf 7449468967)) (node (lf 1548467) (lf 116558702215196) (lf 1548467) (lf 1548467))) (node (node (lf 96217938911367) (lf 5503500310) (lf 1062934733606715404) (lf 96217938911367)) (node (lf 32987295203340) (lf 17114718439) (lf 108861718052886) (lf 32987295203340)) (node (lf 16308936883) (lf 3228003) (lf 16308936883) (lf 16308936883)) (node (lf 499765) (lf 98966650126366) (lf 499765) (lf 499765)))) (node (node (node (lf 2483134469) (lf 12953575607) (lf 116559775957036) (lf 2483134469)) (node (lf 117108525670547) (lf 133056612319460) (lf 2056408) (lf 117108525670547)) (node (lf 1026919682631049348) (lf 17114783975) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 65424633258007) (lf 9371648634557661675544) (lf 65424633258007) (lf 65424633258007))) (node (node (lf 11208302727) (lf 125358554259588) (lf 98967723868206) (lf 11208302727)) (node (lf 87421443301511) (lf 7047274535) (lf 1130533259983028262) (lf 87421443301511)) (node (lf 7315234859) (lf 15638143161) (lf 7315234859) (lf 7315234859)) (node (lf 12416639157) (lf 7822284261949826400280) (lf 12416639157) (lf 12416639157))) (node (node (lf 1155085) (lf 1728595) (lf 138003205914632) (lf 1155085)) (node (lf 119307280490633) (lf 7315742765) (lf 138004682965102) (lf 119307280490633)) (node (lf 855780147877691534) (lf 3187075) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1564827) (lf 9371720694350722990108) (lf 1564827) (lf 1564827))) (node (node (lf 783713206178758790) (lf 5503533082) (lf 1130511268139532302) (lf 783713206178758790)) (node (lf 990895282651873420) (lf 7986913395) (lf 101166076067876) (lf 990895282651873420)) (node (lf 64325255864357) (lf 3178857) (lf 64325255864357) (lf 64325255864357)) (node (lf 12953559221) (lf 1294366) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 10000375941) (lf 12819292335) (lf 1425454) (lf 10000375941)) (node (lf 99516071190661) (lf 7047258149) (lf 2097307) (lf 99516071190661)) (node (lf 100617059360903) (lf 140204310323383) (lf 100617059360903) (lf 100617059360903)) (node (lf 7010591510958326464662) (lf 139648178307096) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 11208417415) (lf 4765294601) (lf 7822284278442500816950) (lf 11208417415)) (node (lf 100615985488007) (lf 15638257863) (lf 1130512370469748792) (lf 100615985488007)) (node (lf 130303739125925) (lf 2056435) (lf 130303739125925) (lf 130303739125925)) (node (lf 106115288703129) (lf 9371900836136794882072) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 10537246853) (lf 1744981) (lf 1130538755527983112) (lf 10537246853)) (node (lf 237595) (lf 15906676909) (lf 972854494452875272) (lf 237595)) (node (lf 4362461229) (lf 3277107) (lf 4362461229) (lf 4362461229)) (node (lf 1400987) (lf 7822239228152575868956) (lf 1400987) (lf 1400987))) (node (node (lf 939622408) (lf 2056415) (lf 1130533258372415502) (lf 939622408)) (node (lf 855771350710796430) (lf 7852433461) (lf 2097368) (lf 855771350710796430)) (node (lf 101716973740197) (lf 3195245) (lf 101716973740197) (lf 101716973740197)) (node (lf 12685058205) (lf 7084333437505344225310) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 13221798021) (lf 17114325167) (lf 2080894) (lf 13221798021)) (node (lf 117110136348821) (lf 15638241445) (lf 138003206144036) (lf 117110136348821)) (node (lf 126456052375686) (lf 17249001689) (lf 126456052375686) (lf 126456052375686)) (node (lf 1515577) (lf 9371720692151699734552) (lf 1515577) (lf 1515577))) (node (node (lf 83572078723204) (lf 1941701) (lf 139650862661696) (lf 83572078723204)) (node (lf 819742003801809030) (lf 16577781959) (lf 1130531062973005892) (lf 819742003801809030)) (node (lf 1062952877763674252) (lf 8523792446) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 516157) (lf 86871887822876) (lf 516157) (lf 516157))) (node (node (lf 3154370575) (lf 9003002018649834406036) (lf 1130512367516958732) (lf 3154370575)) (node (lf 1269907) (lf 1648378493627318318) (lf 101164197019656) (lf 1269907)) (node (lf 3691421747) (lf 3293515) (lf 3691421747) (lf 3691421747)) (node (lf 4362575925) (lf 116558702215196) (lf 4362575925) (lf 4362575925))) (node (node (lf 14161191059) (lf 1810645) (lf 1130512368188047382) (lf 14161191059)) (node (lf 8191210140077751713934) (lf 16443547829) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103915996881045) (lf 3277173) (lf 103915996881045) (lf 103915996881045)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287))))) (node (node (node (node (lf 1204357) (lf 4228243487) (lf 139648580960286) (lf 1204357)) (node (lf 46732801187861) (lf 17114587295) (lf 13288824902) (lf 46732801187861)) (node (lf 98967590576260) (lf 8523800631) (lf 98967590576260) (lf 98967590576260)) (node (lf 9002857885867424645268) (lf 6715317487938654404632) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 4765048839) (lf 140750441922748) (lf 9371810775139363586092) (lf 4765048839)) (node (lf 3691192343) (lf 1892455) (lf 1130512369261789222) (lf 3691192343)) (node (lf 11745452171) (lf 17248985273) (lf 11745452171) (lf 11745452171)) (node (lf 1405154423445291032) (lf 7822239225953552613400) (lf 1405154423445291032) (lf 1405154423445291032))) (node (node (lf 5033287691) (lf 1630351) (lf 16845438984) (lf 5033287691)) (node (lf 13745371906056) (lf 7449976939) (lf 1130531063107223622) (lf 13745371906056)) (node (lf 7449468943) (lf 9408965512754617893054) (lf 7449468943) (lf 7449468943)) (node (lf 1548459) (lf 1277980) (lf 1548459) (lf 1548459))) (node (node (lf 10671480967) (lf 7919517718) (lf 1130538755796418572) (lf 10671480967)) (node (lf 846763051944411276) (lf 140203773452463) (lf 14496743446) (lf 846763051944411276)) (node (lf 12282388627) (lf 3260771) (lf 12282388627) (lf 12282388627)) (node (lf 4094009373) (lf 100066161770526) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 9463472261) (lf 12953575599) (lf 1409068) (lf 9463472261)) (node (lf 86321931657349) (lf 7315726437) (lf 15570526312) (lf 86321931657349)) (node (lf 1324114368627269638) (lf 17114783927) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 65424633159703) (lf 7084261376612771282968) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 13355786375) (lf 1630279) (lf 105564793733166) (lf 13355786375)) (node (lf 100615985504407) (lf 7986864231) (lf 1130534359494672422) (lf 100615985504407)) (node (lf 3020201997) (lf 1153056760913395896) (lf 3020201997) (lf 3020201997)) (node (lf 106115288719513) (lf 105563317338136) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1946263563) (lf 696403) (lf 1130533257969762312) (lf 1946263563)) (node (lf 119309428007049) (lf 7315693613) (lf 138005219836022) (lf 119309428007049)) (node (lf 1071961176664260774) (lf 3195173) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056383) (lf 95667980976156) (lf 2056383) (lf 2056383))) (node (node (lf 122893) (lf 1810643) (lf 1130512367651176462) (lf 122893)) (node (lf 8117414155484147122316) (lf 16577880243) (lf 14496858148) (lf 8117414155484147122316)) (node (lf 64325255864341) (lf 3211625) (lf 64325255864341) (lf 64325255864341)) (node (lf 12953559213) (lf 6641602572536254922782) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 11074117765) (lf 12819292319) (lf 139649654702126) (lf 11074117765)) (node (lf 117108257235077) (lf 7852630117) (lf 2097403) (lf 117108257235077)) (node (lf 127005875364007) (lf 1144050111280365750) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076653869361651925158) (lf 6715389545532692463640) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 13355901063) (lf 7047012361) (lf 105565330604086) (lf 13355901063)) (node (lf 711652314142883974) (lf 15638257831) (lf 138003206307896) (lf 711652314142883974)) (node (lf 846771849111306380) (lf 2056427) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12953526453) (lf 139648178307096) (lf 12953526453) (lf 12953526453))) (node (node (lf 11610988677) (lf 46734747664404) (lf 10403020812) (lf 11610988677)) (node (lf 253979) (lf 1957999) (lf 972855593964519432) (lf 253979)) (node (lf 385069) (lf 3178809) (lf 385069) (lf 385069)) (node (lf 2056363) (lf 9371765730346996776988) (lf 2056363) (lf 2056363))) (node (node (lf 3422724115) (lf 1826971) (lf 1130512368053829652) (lf 3422724115)) (node (lf 999886538786652302) (lf 13724904574675183108148) (lf 972878685588095012) (lf 999886538786652302)) (node (lf 99517816152213) (lf 3244397) (lf 99517816152213) (lf 99517816152213)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 1105927) (lf 17114325151) (lf 98967589650476) (lf 1105927)) (node (lf 7822230218758660702340) (lf 15906676901) (lf 1062939682415673380) (lf 7822230218758660702340)) (node (lf 3154485291) (lf 17249001657) (lf 3154485291) (lf 3154485291)) (node (lf 35737953558581) (lf 95667712540696) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 83572078723204) (lf 1613965) (lf 139652204838996) (lf 83572078723204)) (node (lf 1253401) (lf 16577781927) (lf 1130534361507938372) (lf 1253401)) (node (lf 1062952877763625100) (lf 8523726910) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 516147) (lf 9371657643955939688476) (lf 516147) (lf 516147))) (node (node (lf 96217938911371) (lf 9002984002601856041108) (lf 118757658820620) (lf 96217938911371)) (node (lf 1269899) (lf 17114718443) (lf 972855594232954892) (lf 1269899)) (node (lf 11289920813158069854226) (lf 3318163) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 4362575901) (lf 139648446742556) (lf 4362575901) (lf 4362575901))) (node (node (lf 14161207443) (lf 14832803997) (lf 138003206029334) (lf 14161207443)) (node (lf 1351717) (lf 16443416757) (lf 1351717) (lf 1351717)) (node (lf 6936804533563976614036) (lf 3252619) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523358271) (lf 100066161770526) (lf 8523358271) (lf 8523358271))))) (node (node (node (node (lf 1204359) (lf 8523341871) (lf 95669054717996) (lf 1204359)) (node (lf 99516071190675) (lf 1594336947366314084) (lf 16845946950) (lf 99516071190675)) (node (lf 125355869642884) (lf 17114783987) (lf 125355869642884) (lf 125355869642884)) (node (lf 1499191) (lf 7084252369413516525592) (lf 1499191) (lf 1499191))) (node (node (lf 9597689991) (lf 15369674949) (lf 116559775957036) (lf 9597689991)) (node (lf 3691241495) (lf 7986815079) (lf 138003206160422) (lf 3691241495)) (node (lf 15772016811) (lf 17248886969) (lf 15772016811) (lf 15772016811)) (node (lf 106115288719541) (lf 100065759117336) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 9597722763) (lf 1958031) (lf 1130494775062216712) (lf 9597722763)) (node (lf 30788003479560) (lf 16040960235) (lf 1130537660177088582) (lf 30788003479560)) (node (lf 61026049777679) (lf 17249067201) (lf 61026049777679) (lf 61026049777679)) (node (lf 1548443) (lf 139648446742556) (lf 1548443) (lf 1548443))) (node (node (lf 11745222791) (lf 14564368537) (lf 10403037198) (lf 11745222791)) (node (lf 990878240020267148) (lf 16040911023) (lf 127553416003606) (lf 990878240020267148)) (node (lf 1089971177462849682) (lf 3309923) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 499757) (lf 105563719991326) (lf 499757) (lf 499757)))) (node (node (node (lf 11074084997) (lf 12953575583) (lf 100067235512366) (lf 11074084997)) (node (lf 99516339658901) (lf 7852597349) (lf 16846225512) (lf 99516339658901)) (node (lf 1324114369164140550) (lf 16577781943) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 4353710855362368126998) (lf 86871619387416) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 10134610055) (lf 15436669062) (lf 105565196386356) (lf 10134610055)) (node (lf 100615582834823) (lf 6912794663) (lf 1130538757541249062) (lf 100615582834823)) (node (lf 7315234853) (lf 1153055660596461752) (lf 7315234853) (lf 7315234853)) (node (lf 12953526455) (lf 9371810764144247308312) (lf 12953526455) (lf 12953526455))) (node (node (lf 3020136461) (lf 16309199059) (lf 1130534357481406472) (lf 3020136461)) (node (lf 972878684850667656) (lf 1639370194860933164) (lf 1130537662727225452) (lf 972878684850667656)) (node (lf 1071961176664260750) (lf 3162407) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1466539) (lf 98966515908636) (lf 1466539) (lf 1466539))) (node (node (lf 122889) (lf 2056413) (lf 138003205963790) (lf 122889)) (node (lf 34086941048854) (lf 2007157) (lf 14497022008) (lf 34086941048854)) (node (lf 64324987297813) (lf 3342697) (lf 64324987297813) (lf 64324987297813)) (node (lf 12953559197) (lf 7084324430306089467934) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 11074183301) (lf 17114325175) (lf 1474612) (lf 11074183301)) (node (lf 99516339626117) (lf 15906709733) (lf 1130494776941264932) (lf 99516339626117)) (node (lf 127005338427527) (lf 17249001717) (lf 127005338427527) (lf 127005338427527)) (node (lf 9076653869361651925142) (lf 7822194189957278826520) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 13356032135) (lf 7046995977) (lf 116560447045686) (lf 13356032135)) (node (lf 819742003801809042) (lf 16040911047) (lf 1130531062167699512) (lf 819742003801809042)) (node (lf 1062952877763674276) (lf 950332) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12416622745) (lf 6715326497336932417564) (lf 12416622745) (lf 12416622745))) (node (node (lf 11611119757) (lf 134704738771141) (lf 738675560435449868) (lf 11611119757)) (node (lf 1286299) (lf 69826438324271) (lf 81372987424776) (lf 1286299)) (node (lf 532527) (lf 3350935) (lf 532527) (lf 532527)) (node (lf 2056347) (lf 105563585773596) (lf 2056347) (lf 2056347))) (node (node (lf 10134659219) (lf 2056403) (lf 10403102742) (lf 10134659219)) (node (lf 999903581552459926) (lf 16443662517) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101716973625493) (lf 3211631) (lf 101716973625493) (lf 101716973625493)) (node (lf 4362592311) (lf 7084360459103108497438) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 2617319431) (lf 35738289143864) (lf 7084369473998944649260) (lf 2617319431)) (node (lf 1237015) (lf 16443547845) (lf 1130537657895387172) (lf 1237015)) (node (lf 11745468587) (lf 16577798361) (lf 11745468587) (lf 11745468587)) (node (lf 31339772813337) (lf 7084360455804573614104) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 9195012228) (lf 1941645) (lf 1130481580922486792) (lf 9195012228)) (node (lf 13745439023113) (lf 15503777959) (lf 1130537660042870852) (lf 13745439023113)) (node (lf 1433647) (lf 9445881521099734106334) (lf 1433647) (lf 1433647)) (node (lf 279256165601591322) (lf 95667980976156) (lf 279256165601591322) (lf 279256165601591322))) (node (node (lf 10671480971) (lf 9003002018649834291348) (lf 138003205947404) (lf 10671480971)) (node (lf 1286173) (lf 140203773485231) (lf 101165002326036) (lf 1286173)) (node (lf 12282405043) (lf 3162467) (lf 12282405043) (lf 12282405043)) (node (lf 532541) (lf 94568603549726) (lf 532541) (lf 532541))) (node (node (lf 1220629) (lf 1810589) (lf 1130531059885998102) (lf 1220629)) (node (lf 1315106069726666756) (lf 2023543) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 9002857885867424759972) (lf 3187075) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039))))) (node (node (node (node (lf 80273610948740) (lf 8523341855) (lf 105564659515436) (lf 80273610948740)) (node (lf 99516339626131) (lf 1892581) (lf 1769627) (lf 99516339626131)) (node (lf 125356406513796) (lf 16577880247) (lf 125356406513796) (lf 125356406513796)) (node (lf 31339772698647) (lf 85772107743256) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 10134560903) (lf 14295801989) (lf 139649520484396) (lf 10134560903)) (node (lf 87421443301523) (lf 7047274567) (lf 1130531060959739942) (lf 87421443301523)) (node (lf 1417261) (lf 17248755897) (lf 1417261) (lf 1417261)) (node (lf 101717107974297) (lf 9371765728147973521432) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 765696608578928779) (lf 130856783495310) (lf 1130511267736879112) (lf 765696608578928779)) (node (lf 101715094462601) (lf 1941613) (lf 138004280311912) (lf 101715094462601)) (node (lf 131403384938639) (lf 17249059008) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056381) (lf 6715389547731715719196) (lf 2056381) (lf 2056381))) (node (node (lf 11745353871) (lf 14564360344) (lf 1130493675953225742) (lf 11745353871)) (node (lf 990895282651873428) (lf 17114718383) (lf 17181098006) (lf 990895282651873428)) (node (lf 1482805) (lf 3342691) (lf 1482805) (lf 1482805)) (node (lf 499741) (lf 116558836432926) (lf 499741) (lf 499741)))) (node (node (node (lf 13221568645) (lf 17114341567) (lf 105564793733166) (lf 13221568645)) (node (lf 117108525703317) (lf 7047258181) (lf 15838961772) (lf 117108525703317)) (node (lf 10847144912193109417990) (lf 140204310421687) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 135801968320663) (lf 1245208) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 11208351879) (lf 7047012421) (lf 139650057355316) (lf 11208351879)) (node (lf 100615985488019) (lf 16040927463) (lf 1130511270958104632) (lf 100615985488019)) (node (lf 7315234829) (lf 2089211) (lf 7315234829) (lf 7315234829)) (node (lf 12416639129) (lf 116558433779736) (lf 12416639129) (lf 12416639129))) (node (node (lf 10537246859) (lf 14295916691) (lf 1130537656016338952) (lf 10537246859)) (node (lf 972878684850651272) (lf 15906726061) (lf 140754334629998) (lf 972878684850651272)) (node (lf 8781505959233624260750) (lf 3326247) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056371) (lf 7084369465202851627036) (lf 2056371) (lf 2056371))) (node (node (lf 106505) (lf 1810587) (lf 1130531059349127182) (lf 106505)) (node (lf 34086941048846) (lf 7852564533) (lf 16376332404) (lf 34086941048846)) (node (lf 2213861519564692815892) (lf 3178861) (lf 2213861519564692815892) (lf 2213861519564692815892)) (node (lf 12685058221) (lf 94568603549726) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 13221666949) (lf 12819226783) (lf 1490998) (lf 13221666949)) (node (lf 117108525670533) (lf 15638241477) (lf 1130512369127571492) (lf 117108525670533)) (node (lf 126455515504774) (lf 17249001705) (lf 126455515504774) (lf 126455515504774)) (node (lf 9076653868811560468630) (lf 94568200896536) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 204809) (lf 181426532737034) (lf 116561118134336) (lf 204809)) (node (lf 819738705199775878) (lf 16040911015) (lf 138003206406212) (lf 819738705199775878)) (node (lf 1062944631225090188) (lf 884796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12953526425) (lf 7084261378811794538524) (lf 12953526425) (lf 12953526425))) (node (node (lf 2080497675) (lf 119311307415701) (lf 1130494775330652172) (lf 2080497675)) (node (lf 1302683) (lf 69826438291503) (lf 82472499068936) (lf 1302683)) (node (lf 532525) (lf 3244363) (lf 532525) (lf 532525)) (node (lf 9224227824150015983770) (lf 9371810766343270563868) (lf 9224227824150015983770) (lf 9224227824150015983770))) (node (node (lf 12013707411) (lf 1126021967398977690) (lf 1130511268676403222) (lf 12013707411)) (node (lf 999903581552459918) (lf 16443547861) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 134702591025317) (lf 3285391) (lf 134702591025317) (lf 134702591025317)) (node (lf 4362592303) (lf 98966650126366) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 2617368583) (lf 106115624304824) (lf 100067101294636) (lf 2617368583)) (node (lf 30238650343447) (lf 16443547813) (lf 1130538757407031332) (lf 30238650343447)) (node (lf 11611234443) (lf 16577667257) (lf 11611234443) (lf 11611234443)) (node (lf 35737953558553) (lf 98966247473176) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10201669766) (lf 129757137633420) (lf 1130485978969063432) (lf 10201669766)) (node (lf 31337759301653) (lf 197919140266084) (lf 140754334285892) (lf 31337759301653)) (node (lf 3154436111) (lf 9445881521099733975230) (lf 3154436111) (lf 3154436111)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861))) (node (node (lf 11745222795) (lf 7986634775) (lf 1130531059214909452) (lf 11745222795)) (node (lf 32987295203348) (lf 16040943791) (lf 101165136543766) (lf 32987295203348)) (node (lf 12148170899) (lf 3195235) (lf 12148170899) (lf 12148170899)) (node (lf 4094074909) (lf 95668115193886) (lf 4094074909) (lf 4094074909))) (node (node (lf 29139004497941) (lf 2089183) (lf 13154607172) (lf 29139004497941)) (node (lf 99517413499013) (lf 8523800691) (lf 99517413499013) (lf 99517413499013)) (node (lf 9002857885867424759956) (lf 3219847) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 4228309023) (lf 105563719991326) (lf 4228309023) (lf 4228309023))))))
set_option maxRecDepth 524288 in
private def p10390 : Prog := (q (q (ReplayFast.packedGroup 6 0x5c610684fa8173083428540b38172091a056c0ad016504c60f781710261088610682208a6705740c841318262075a1a0c0f5005a13f213dc06301e1026613d8098821709fc085829d068105ce0b981d6814f0a0407a80a709f9064e0ae830b032514ae01380b68937079c24d4135820204d208cc02902310c4610c831085b70c2c16d451f82ba04ec1a783310a3d067e0fa819f0439148e1b5825d0599147e0ae834f04220ccc089431185c60b7418840a7814e018a156c513055a03b2135c26b047d14562488493069d11fe173847e893707bc17582b3066e073424d450d866604840eb413b83de040417c817c815302a409d450180aa038a24dc049058e04e20afc10105f20602032c30b08c1018e031852a80bf019402f406181b2057c280405b80c2016a247c0ff0122060204ac0950a8d122e02c820301dd0ade0558376822f0adc0188116838707340e1817c80b7016c003448381ea01ec05b447f8432118408e806706ee063c0a743118a020584144430f86220c3a232c16103ad1186141821b068511761718288861f0c3c144404584f6011222dc30b06a90c3610981d681d70294076409983de026402a80ea82270a24183811303250c1e183830d0511114e0ae850c858b0bec162401d803a14ca081c20102050ace0f380e0821709fc159400b8056002a011c02302150d6e06a835a811f07b4047437785020dda1b1c0190a29042601a8362812f0064084404589f203a40228096858b057404c82c485d7079c06f82eb06bd0206040844183ce037a1bbc21700ce03e21a6c30b03290cf622e845b04ed0ca605080ec85b70a0c10d833e8583052c0a680450a6d04d60f7813502f90ace170830906790a7616d8288852b086c14e423d803a0dda034c48f047a01a2139c32902fd05d60ba82588393079c19b412d806a148a095c191030e1032034c06908a601ac0378465004a1102034c12b047201a4229847f025a090c035846480d304ac0e8827303920a5416082af05660ac40a58069048d0b160d4817e84df0b141a6412d890608bc245412b825a04ac0e281d10272102a096c26f01b6036428f823e825704ac0968460825704ac097849a80d3036c06b806888ab0d2c1b582be825b04b422a454b81a209a22a4c213015603c22a3c05101d501360f1804d01c1151618582150a7f09fc19f4539836e14fa0d8c1e903620882175c07d0a7101de17580768a8706cc1104541868a02d229fc1ed044102ce08880b285e3078417883348a7b05740bf453b836e087a29cc2ed02fd14de017800689ff083c111c345044501fe03f80de826b073409a410386060ce200ac01502050ab604e82fd0329059601684fe82170ab4085407780ee05920a3c02f028d08a615082288a6b0a440044229803208a2299c14506ed03f60ae81948013002409580fc8a630a7c083452f82ba08440ca410585660a6408c8117020e0d3c08245258542041a28ac2a1020900e60128038811b02341b3c1f104fa13e20a3c14706cd143610981948a1305740bd4503841a088a1bfc21503ad0dee0f684f88017002c01e429d850603e2079c28101e5007e00f829c86ef0aa40854367856e045a1b2c281043613f21b1c2bd045903be06980ee86b709f428440e181a20382076c0d301d90d461ad835082b70ddc0ad423786f608da142c36705090d861b2828486b30d8c142435786c20a1211bc357046d0d461ac823682b70d440ad410d804604321bac20b0a190cf6197833c867f0cbc19f4341865e0d02071c0d501c5039606a80e481d7035407540f381ae03ca07cc0d701f103c606b80f086bf079c19a418f8062063a1aac27f06bd0b6615c82d88277029c0034137826e070c09d434f8422140a15dc355069d063e0c782ba86e309fc13b405f80be001a14ec2a905390d7e173852485b300cc116429785b20a141ba837f06bd09761bf837084af0a5c00bc257002d096e12d826b04b90db616182cc824b04940eb4017802e08a2086c2ad02190a7609f810a8383086c14180f48307060c1a741a3853a09540d1418386aa0db415f4181830607040c04513840e0ce205cc0350a2502d610c8514800b02e400280b48a5b004c081410985420422295c05d000d02ce108819080eb01d4059452980ea026a293c04500d101ee06b807b04ed0226044827b09f103de10b80f681d30354074437d8416087a1bcc37706f10d4e0ae81d6869b0adc14441a3801e08a2010c021030e042c0bbc1a3069a0df41a9409f81a607fc04f80ec81eb035c07a4041801a0a7c0bb8106807f0104000803e8a4b08641a14523857a045a290c15d03250d0e19783428a3f0064003451d84f209da1a5c37f0695011e06d80468a370ad415e814a8a33090c120814c85770aec08c451783e6023a04bc0970112001a047c27b011d03de14080d700ce03da288c0d50a211456197827f05ce0d021b9c37b06e5144e15e81188a2309f40f680e88a0f07ac28340e784fa039a287c049058e141a286c1eb043d142e0d884fa8a1301440744507823a04e203dc07b01e9098e12582628a0b01f417682588a070574280c11d03de075a06fc0d101bd0d761be834c86930d241ae828489ff01d400344fd81ae03da27dc1e9043d039e06a805503e603a2047c0d5011e039a27cc0d501cd13de06881db01bd13d606981f901d9) (q (ReplayFast.packedGroup 6 0x31e00b813080f706a428f40798432075a022c50f09d100fe0ac818c8027066c009403b829a09bc0a4402589fa0d0402240238882141419a402185c20a7200fc4fd037e03a200ec18106c608fa00dc24b04c1003e0d485208017066c17c4009892600240e581c7043e0cbc1a3400980f2006c004849306460c6c19381690196132c2528241054a13240c180208013006c249800f0482005c191831b064e05a400e800b0012118c25680c7093d00260b48017054a0afc1b58009069600fc24a400982d20dac1b4834b06ba007c00b80230012090c233402384e209b413a833c803b074c0e5814b089a0074208400f8036124c191832702d201ec25e82a7002e003c24b82bf06d60d2c29a823b08b1003e25e800f054e005c138826d04ea126425282bf06d60da41a5835d0a6a008c207833d027a009401d403f8a6a115a00dc493007e006c22180cb84660c9c260403f807e032c244407980f212320b4c01705220a3424e40c78a6a0aa422a403b84e2072c01d407b864e112201dc03b018e149a03cc325092500b603c807b037e13e2008c211023a05741a7806101b601a40088007005a149205ec4df09b202f426e4145834e14ba0a0c1d90342087209fc1a9055904b60ed8028824f0824093412b834a1482093c1a501f9043e1038328821b06ac1ba410783d6065207cc20f068a14e2037c1e900dd03260ae8215069901be0ae81a502fd01660ee819e8083081419d403d865e0dc201ac4ef09da05a42754033842a064a015c1e902ba0694175402983f60872013c26504b500860a0823c803b04f40a0812d0889006e0e981cb0a3204b200bc01d002e0064114802104ae122200bc01b002e12142218231090100860e3826d039e09d417d827304b1007624680170036121411984428037005c006803d0036041c00c8531003a130c26284bd007e00a4153802708f2128c012846b04e2072c0e780bb01960324258802108e5007600d8019001a041c01e8025004e00a401f84810396074c0a4822f08de129c263813f01960072010c16b0041006e01f803d004a09c400b83330662006c01984c3053200ac1444033807a009c00b84790052128c012846b0176059c13881cb039e0a9c01084b1019600ca010c0f90332061c0c883e300b2008200dc03d0176059c0138029003608bc0208199021a01bc0e381cf08f600d423b410d838e073c25284a1006b032401a406f830e0432020c1c7039e00cc06580c9095e00d60d1817e8067005c1368275097a12cc114804102e9006e01e802504e2005c00d848d00570abc123401d88fa129c0e581cf025612d200dc1cb03a600f4012802902920ccc19882890202142c0714017802e0fb4015401780360ac400b84b9056201ba00bc01b0066071c0e7803506c60a8400c846d0452049c14382a3056a043c00e84c9002e09540bf8327099d007623682a3057e0d8c093836b06d209741ae801d06da08e4238410f895212ac161852309a100d601a8109094100d6154824109760afc1b4835d003a090c2344033803600cc25b831d064212fa019c01904520bec145402b8036111c22f836280370cc4199801b05120a8c1438313046a0a3c1f68445048610f40c1801e80370c4c11a829f05360a3c0e581cf048608b400d8033006a00ac21f84450892112c227843d0552090422682c3028a043c228831f03220ae2087c2e903160a1415d810e86271234158c29905610ae6198832f05720c4a238c24308e10a1e1998331050d117e0e981c708bd0a2e145828d0472133222fc23b047204e2037c06f0476117a158c33306620ac2254c4a1047212a2268c28b057d005e1508016897b130411784b688db0ccc19882a105110a9e15382a90945103e252801f08d90c76147828d09790c4619783108363086c0d84177841e14fa086c17702190c5e18b831d09e1101e03e825a858b077c06f4221840a0ce20c9c1a9032507460f68220838b07c4162407f83be01fa034c1d100d20b1c0e28138880b079419a42bd83f20ca2018c03100e90a1e15e828880db01b4269806f09b508b6143822c80db01ac03684d0818b00dc062430d81ae0c321f8c1db01c10f961ee83e487db00ac01ec00d00790dfe197815d06fd0f7e048808500c500be1ef83ec805b00b4017853287bb055c1ee40e381c610121f6c3ed02a60fc2202c40f02a6101a1efc3df03ff05441ee40e583f203ba071c15702aa101200ac52d002a038a063c0c701e9004e0ac81ff0025022e13e808b01c914060f9850081cb0144072450383da140a274c4e902db05b406f418d833a063209bc2c7026d0d0e13f8289061e0b841a1453b8a1e08720cac20d0a75058e0b1819485630ac4144453f868a0cfa29bc21506160d1429f450f83ce143a292c1110291041e14c81068a1f037c0b5835e82db05b41af445d83be020c06f42f983ea08720bdc1e702f503ae0ff80ea82f70acc2878336803300642924013814a0632008c013002205ea16ec2dd08b90b9610380ec85bf081c077423f84f208fa16cc1e906f902ce059814e84030a0c033837705ce0d5416c8246808f048c02780468227057417c82f502250496199812481630b7c1728288815f02c4057800683130804289818901d911961988464812b09f40f88094855b081c15644fb82f60a7c0bf430d82ba0c320d8c3450361) (ReplayFast.packedGroup 6 0x13407b83ee805b00b42a5403182ba02b4042802181b6058a003c1670036001c0b680050062039c1c683ab00d60e1a002c00702ce006c010832f03de00c4002815d069e124424380c9006601d40bf4005800e039c0188007000a059c00d816d00420cbc10c806103de047401c804900a60b04171803b014211d427384e308ca0c441908327026900ee02183f100b20ed201cc21903de04740348139032e04cc03c84650316031c01d809101fe05cc28d8039022a0414055404382f60eda010c00702ce006c0b683470a2a059c00d816d068e00c401080a1000a139a010c03100b90076149801781a6081c19d833905be0b9416182ab05fe097c1ab8269008608da003c00700420eac007c157072d001e00e8367010e01b404a81f101aa059c00d809f082e08440ae81a9024a03a400b8123000e0444019800f05fa144c20c402180da0074037839700420ebc0e280568043079401083b30a6e015a037c06d003a00c4050810f0652027c0dc8417038a14dc19a843b05da098c093806e80db00c41f4401d8062059c00d80af003a0e341cb8387075613d404e806d0766032402b406d80f602e41d2401d815e020400e82bd07a90076076806d05f6027c00e8432810300c405783b907fe020402c840107f60bec00ec1a9003902e6108815d027d02be0b3816d0035005e0ae81ab002e05f2055c0bd015602fc06040ab89ca138411984d681530e4c0818398813303441d64091839a058416e814a8063059c07b801b8002104400d803080af03ac1d2403189160e3200dc4110252015c0008411012214dc0ae81b303d2006c0b581c500620bf411081a2803714dc0ae8209036607a4175801b077205740d9813b041207a406a85010a1a0c1c018401b8802100c1f7801b0809024602b8001031201761fd81030805015e208800100ae0e3c04880e7025207dc02e83b8812304a41ff40578822000402b8129018501760cf81990935015e0ff83fe8043081c069824b066e0ce4077826905960b2417f830100ae00b2000c00108520084000805d02d207a41de817901f901760c48021800204842154001882a024402e80210001024602e80010362038a036c3d5010210da000c05d03120002031c2b303920124054400180ba0484071806303820a0c057832f01ae0d9400081650325018e10d80e3022e025402a85010132021c031827b0a56099c036405d80ba02e402e81210872038c05584330606088202ec0910242017200dc2ed0a7a01f400d405d81be04241ea809502060814110833b082e0bf416982130352003c229805d01b9042621c80df836605c206ec2810212091a00ec1e70566110419b804900fa0b1c00e40d182060e82048c1210832024406e82210606064c0f480d102f20e92068c08102f210d2048c251040a0cec11082d505ae0bfc0f3833702860cd2039c2050236078c068833b04420cdc16a8303059606f408f807301bd00861b2821b036a024405383df091e057c17a80208243055420840fd8826040c2064091843606040af809102b100ee0e68161007502160428091000d032e07f8006818705441d5402383ce008a041c3850752020c1ce40b781aa07cc03c40af8352057406b80af016e048409d82f50195006e125825304420bf407e809d003608c4061411f840a08840de82ff0602056a03ac11100e9045e18580c90066045c23040af81ae02dc0d480af038500960f98024807f028c01f402584360a0c012410183d613fa057c32f03de0c3408f821502ba035c286810101fe0c3c0578461028e0a520b1c1230355056e0ad8358813714a40b1809a82f306a40c3405d80ba02ba0bac1a9093504a6101832880f707740ba81290391004603d81d5002103b60ed81f9043a05e407641ab84220d4a008c1a90021069617883f683470bac1dd4179817e13da0b9c17902e5000e1988002831307a40c4404583ce0112008c1ef0021067e0ed821c82a305441cb419b83ba0872060c0c109a9065e09c829b02650656215848b07fd064e1ea843701020eaa09ac18b026901e6197811d00f106460aa839a831b05541f94147828e05740cb418b85a20b3c144414183f605020bfc321064e05fa0b9c01702e5042e287812c81eb077c070405b85ee042c010c02100b503ce1958317065902a6163826a811302241b6408b83d606dc1be402d86a20d8200fc281011609f401680f30152007a055c1ef01ae057405582130a9214341ef80f482870a4c179837906b102261b98356807f07f401f405b862a1182027c51106b6022402780af00b501c60a1807081cb0794103833b0a26101419b82e905560a4c164829680d70fc403580e48313083c1a28542830f0574175418380aa141a095c3450a05049e17e8031824e00c4095418184fe0cfc182810a82bf06d40af40a9809e02a20bac20701a606240de416d83660b620b5c2fb00dd05a60f6820d06b60a0427e802d80ba00b2078c20d014d016e10b805b01e1059628e824f00c5056610d80a681eb05740d484fb060e03f2016c28104fa018c01681cb038e03d40b284f8805b03540168276816f07bc1bf4003849a1472000c003000202da0a6c3c5029301fc1c8413d815e0dda005c1d9001503a60d480e8820b005c082412b841204aa064c1a9019104c61a084828227077c0b640e98422044a065c2150685))) (q (q (ReplayFast.packedGroup 6 0x6c012801502160784000833706be0bbc00b80f700390056012801b0042006c0128003002a0e12012c005004a009e00183c28037006c01380070291009e002801b004b06bc132850f09d9006e001800707890056001802e8027001c03f804d073100160008005002a004c0ef807f01ea117408180490746003419b850f058e04b428384308027000c00a80050206014a002c0030002005400981df00fe03d4162845d0092001419b850f009a0b1c09683950a0e020a002c01500260014085800d0006005400981df0002061419b835f0526005c15b801a804707ac0bd402183b2000c01481a10701004e0018026800b0004086800c8007003c001802d000a0084009802d000a0fdc001c02d0006068401181fb0335008e0168003000e00940ab8426802b0bc40114013821e00b2001c003001300cc08184168007000401680030066078419b82c70306043c004801307d100260d681e1066a0bb401682f103da0004105827d000a02ec200837b03a20d6c00a80350632026a001c033005a00040f08337058e01bc081810f07fe0354004806705020ddc023851d0006027412482610456091c058822504d6014409e84328067001c20c402d80da0e3a009c1ed009d003e07b80018822004c016800102a6003a017c07f02820f52007c1e1040a0cec19c8335066e0b5c16a82ff001d00b6003802d002600bc000807f07b500be0098169005a004c0008007008610e2016c02f000e00b4009814d000100be009802f020e0032017c155000e10e2016c013005a01cc0aa800702d20eb2016c0130002001c03682f10761008e003843a8043001c217401d871601fc1fa401b80360edc0ba83f8803701a41fa401380660fcc009801d0772008400d838d00fe0fda010c279000e100c102800d04ca0ce4010830307ee05d41fd402183ce081419d833905ae0b5417f802301c20d7c124804b05de00b200ec00708060fcc102807300360e341fb81e100820ce419b82d705aa0bfc19a82ef069200dc1b78071025e0b32009c033000e100c2008013001a01b41dc805b03de05e401d401380360692007c2ef0111001e007800700260cbc015821900c2007408e80b506aa0b9c0da8309062a0c64247805f029e063c08c80cc803b07bc0d38021005e057428480ad0195003e00e800f002600f4006839f057a08041fb403d801e0074009803d079a01ac23f83f6807b004c05b835508b601dc280401d801e00fc21640138242003c0008062801f004c03f8013003a086c00780bb06ca0a0c197802704f204c41228064804f0bc41ec401d802601fc009801d001e0af41dc401d802601fc01f800f07a9004e00e80f700250076013801d0321009e00e803f075500760098027003900c60fa8030804f003423f8120803b004c01f803d00dd004e013845b003a004c00583fa8027009c1aa82fd08b60074007816700d6004a013c01d031a003c0aa806b0795007601f82f104fe018c10c80b506aa0b9c22d8315008a0e2c1fe800d004e007408e805f016501160758432801f039c007803f0402038a012c1d90342140402a819b00fa06ec0b7833701f604da007c02501ce0f740068025057a003a012c04500ba00fc100802501c5011601f804500e6018c22d83ab00ae0ffa039c517001901b6073800c808b059c031845b008a016a031c03f03290176037803f8a8200fa02bc09f082d00fe02b805d000201fc1418169068a0b6c0bb82fd079600fc20b405d80ae02ec00d805d0822122c1f0405d80ae0d14107806307e609fc2a2833f00ba105a031c5450089017617e803e80af040402b812b001a0e5c026838680af0d142a2800d071a003402b404581d6105a00cc1670032101c1624013882e0ee400983cc808706840fb819a8077040c1fd403183be14ea017c1a70061007613c802e800b02ec002401b82ce006a006c06d001a011402e803b005609940db804300c6079c19b8335003a109a031c27907d601cc011811300c613ca039c50f07d5010e107804280c7025c031403b808a017401d820f036e0994021c34501e60bdc0c0403b808601b40f1803b083101b6022805d011e0f0a02ec06d084a01b4178805c80db01e4039804500ea03e4036843a80f301cc00683e680eb01cc02683d880e700ac178841480df0bc421b406d8916039202dc1a508010116022805b001a0ffc075819508b610ca022c04500b61082034c2f107f90116022805b0916039421c405d8056106a02dc1570815014e17883d0808b00341f24043801a0fa201ec0d70506000c10d805b0436009c053401f847e025c022400d803e03dc00083c3007a099407181b701e2024c067800d0089009e0498227004d00f600f803d081201341e0803d81ee0bc4000403987ae040c1e7402f81b2093c01e402b808600e40b3802b000200ba021c0430072059c01580010822001c0c4808d077201cc20140438072059c015800107dd00ee19b82cb002d00e6015803389161042015c02b011a001a015c0390066001c015803b0792081c19c82e505fa02740a280a5078d00ee075845b082d00ae01c8033000e06d4035803b008605740158211055a108a021c0eb083d00ee019806b007203ac2a0845b083900e601c803302ae013400381b507aa03ac105841702ba0ab41ed40398432055c02683d503d2088a019c0f70772) (ReplayFast.packedGroup 2 0xc003838907a6067405180c4801b001400a800b001a001c03f83a700620eb2006c003000e0e241e9805907ad002e005811306be0bb4132801909d5002e005800302060efa005c00d0006000400383d30016022c01c4015800a005401381df035a03d40248017066e0b1c00f40138026005e0118000802b)) (q (ReplayFast.packedGroup 1 0x34001807f001e005c003804d0151003e03f80070a1e04b404c4003800a0054006800b0006040c1c1810f001e0ed2006c005002a002c00680130016) (ReplayFast.packedGroup 0 0x90002000c008802a8007105400280150016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10390 : (runProg 5 (evenMask 217) (s10390,get4 s10390 0) p10390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  intro h16 h20 h24 h43 h56 h62 h64 h80 h84 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u8 := (R (R (R (R (R Z4795 u20 20) u56 56) u72 72) u84 84) u120 120)
  have u36 := (R (R (R (R (R Z5378 u20 20) u56 56) u84 84) u100 100) u120 120)
  have u48 := (R (R (R (R (R Z5408 u20 20) u56 56) u84 84) u112 112) u120 120)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u44 := (R u48 (R u43 (R u36 Z2247 36) 43) 48)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u176 := (R (R u48 (R (R (R (R Z2456 u40 40) u44 44) u46 46) u47 47) 48) u64 64)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s10390 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u29 Z1566 29),(R (R Z5294 u56 56) u120 120),(R u65 Z19 65)⟩,⟨Z472,(R u109 (R u103 Z2423 103) 109),(R (R Z6312 u16 16) u80 80),Z472⟩,⟨Z927,(R u43 Z3016 43),Z927,Z927⟩,⟨Z1357,(R (R Z4905 u20 20) u84 84),Z1357,Z1357⟩⟩,⟨⟨(R u1 Z102 1),(R Z1655 u80 80),(R (R Z5460 u56 56) u120 120),(R u1 Z102 1)⟩,⟨(R u43 Z519 43),(R u113 Z2558 113),Z6412,(R u43 Z519 43)⟩,⟨(R u93 Z1077 93),(R u124 Z3090 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1425,Z4991,Z1425,Z1425⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R u104 (R u103 Z2009 103) 104),(R (R Z5970 u16 16) u80 80),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z573,(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z6576 u44 44),Z573⟩,⟨(R u24 Z1155 24),Z3261,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u93 Z1485 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩⟩,⟨⟨Z343,(R (R (R (R u43 Z2211 43) u44 44) u47 47) u171 171),Z6082,Z343⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),(R u103 Z2830 103),(R (R Z7298 u16 16) u80 80),(R (R (R Z695 u16 16) u46 46) u142 142)⟩,⟨(R u93 Z1287 93),Z3769,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5195 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1580 93),(R (R Z5320 u20 20) u84 84),(R u1 Z41 1)⟩,⟨Z492,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z6324 u16 16) u44 44) u80 80),Z492⟩,⟨(R Z934 u81 81),(R u124 Z3030 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1376,Z4920,Z1376,Z1376⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1762 u97 97) u100 100),(R (R Z5517 u56 56) u120 120),(R u65 Z117 65)⟩,⟨Z543,(R u49 Z2579 49),Z6432,Z543⟩,⟨(R u24 Z1099 24),(R u124 Z3098 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u124 Z1443 124),Z5005,(R u124 Z1443 124),(R u124 Z1443 124)⟩⟩,⟨⟨Z247,Z2083,(R Z6004 u44 44),Z247⟩,⟨Z606,(R u62 Z2743 62),(R Z6640 u44 44),Z606⟩,⟨(R Z1195 u88 88),Z3318,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u93 Z1491 93),Z5101,(R u93 Z1491 93),(R u93 Z1491 93)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61) u173 173),Z6132,(R Z347 u72 72)⟩,⟨(R Z721 u80 80),(R u49 Z2895 49),(R (R Z7400 u16 16) u80 80),(R Z721 u80 80)⟩,⟨Z1322,Z3793,Z1322,Z1322⟩,⟨(R u93 Z1527 93),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u93 Z1590 93),(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),(R u65 Z66 65)⟩,⟨Z499,(R u49 Z2526 49),(R (R (R Z6346 u16 16) u64 64) u80 80),Z499⟩,⟨Z979,Z3043,Z979,Z979⟩,⟨Z1407,(R (R Z4951 u20 20) u84 84),Z1407,Z1407⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1822 36),Z5656,(R u65 Z128 65)⟩,⟨Z555,(R u113 Z2604 113),Z6500,Z555⟩,⟨Z1128,(R u109 (R u93 Z3150 93) 109),Z1128,Z1128⟩,⟨Z1451,Z5041,Z1451,Z1451⟩⟩,⟨⟨(R u102 Z291 102),Z2136,Z6024,(R u102 Z291 102)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u102 Z2779 102),(R Z6724 u44 44),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u24 Z1203 24),Z3559,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u93 Z1496 93),Z5131,(R u93 Z1496 93),(R u93 Z1496 93)⟩⟩,⟨⟨(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136),(R u109 Z2320 109),Z6152,(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136)⟩,⟨(R Z771 u80 80),(R u62 Z2965 62),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R Z771 u80 80)⟩,⟨Z1335,Z3811,Z1335,Z1335⟩,⟨(R u93 Z1532 93),Z5224,(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u93 Z1594 93),(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),(R u65 Z71 65)⟩,⟨Z504,(R u113 Z2552 113),(R Z6376 u44 44),Z504⟩,⟨(R (R Z986 u81 81) u84 84),(R u124 Z3084 124),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1413,Z4965,Z1413,Z1413⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u104 (R u102 Z1962 102) 104),(R (R Z5749 u56 56) u120 120),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z563 u107 107),(R u113 Z2615 113),Z6548,(R Z563 u107 107)⟩,⟨(R Z1145 u88 88),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u29 Z1468 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩⟩,⟨⟨(R u8 Z308 8),Z2185,Z6068,(R u8 Z308 8)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z2810 u39 39) u56 56),(R (R Z6782 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1255 29),Z3668,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u29 Z1501 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨(R u65 Z441 65),(R u109 (R u102 Z2360 102) 109),Z6260,(R u65 Z441 65)⟩,⟨Z776,(R u124 Z2987 124),Z776,Z776⟩,⟨Z1350,Z3847,Z1350,Z1350⟩,⟨(R u29 Z1556 29),Z5247,(R u29 Z1556 29),(R u29 Z1556 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1567 29),(R (R Z5309 u56 56) u120 120),(R u65 Z21 65)⟩,⟨Z478,(R u109 Z2424 109),(R (R Z6314 u16 16) u80 80),Z478⟩,⟨(R (R Z930 u81 81) u84 84),(R u43 Z3018 43),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1359,Z4909,Z1359,Z1359⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1656 u80 80) u88 88),Z5463,(R u1 Z104 1)⟩,⟨(R u43 Z522 43),Z2575,Z6416,(R u43 Z522 43)⟩,⟨(R u93 Z1082 93),(R u124 Z3091 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4995,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R u104 (R u103 Z2010 103) 104),(R (R Z5972 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R u49 Z2682 49),Z6580,(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R u24 Z1158 24),Z3263,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R (R u43 Z2212 43) u44 44) u47 47) u171 171),Z6096,(R u103 Z344 103)⟩,⟨(R Z718 u80 80),Z2831,(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1292 93),Z3771,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u29 Z1508 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u93 Z1581 93),(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),(R u65 Z62 65)⟩,⟨Z496,(R u49 Z2523 49),(R (R Z6326 u16 16) u80 80),Z496⟩,⟨(R (R Z959 u17 17) u20 20),(R u124 Z3032 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1380,Z4926,Z1380,Z1380⟩⟩,⟨⟨(R u65 Z118 65),Z1765,(R (R Z5538 u56 56) u120 120),(R u65 Z118 65)⟩,⟨Z544,(R u49 Z2586 49),Z6436,Z544⟩,⟨(R u24 Z1107 24),(R u124 Z3101 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1445,(R (R Z5008 u56 56) u120 120),Z1445,Z1445⟩⟩,⟨⟨(R u8 Z249 8),(R u45 (R u43 Z2084 43) 45),Z6012,(R u8 Z249 8)⟩,⟨Z611,(R u62 Z2752 62),(R Z6648 u44 44),Z611⟩,⟨(R Z1196 u88 88),Z3489,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u93 Z1492 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R u109 Z2314 109),Z6136,(R u24 (R u8 Z356 8) 24)⟩,⟨Z722,(R u113 Z2934 113),(R (R (R Z7404 u16 16) u44 44) u80 80),Z722⟩,⟨Z1323,Z3794,Z1323,Z1323⟩,⟨(R u93 Z1528 93),Z5209,(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u93 Z1591 93),(R (R Z5339 u20 20) u84 84),(R u65 Z67 65)⟩,⟨Z500,(R u49 Z2527 49),(R (R (R Z6348 u16 16) u64 64) u80 80),Z500⟩,⟨Z980,(R Z3051 u107 107),Z980,Z980⟩,⟨Z1408,Z4954,Z1408,Z1408⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1828 36),(R (R Z5659 u56 56) u120 120),(R u65 Z129 65)⟩,⟨(R Z560 u107 107),(R u113 Z2605 113),(R Z6508 u44 44),(R Z560 u107 107)⟩,⟨(R Z1142 u88 88),(R u109 (R u93 Z3151 93) 109),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u124 Z1452 124),(R (R Z5053 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z2158 u44 44) u46 46) u170 170),(R (R Z6042 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2787,(R Z6741 u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z3581,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u93 Z1497 93),Z5137,(R u93 Z1497 93),(R u93 Z1497 93)⟩⟩,⟨⟨(R u1 Z414 1),(R u109 Z2321 109),Z6200,(R u1 Z414 1)⟩,⟨(R Z772 u80 80),(R Z2970 u60 60),(R Z7515 u44 44),(R Z772 u80 80)⟩,⟨Z1341,Z3813,Z1341,Z1341⟩,⟨(R u93 Z1534 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩⟩,⟨⟨⟨Z88,(R u93 Z1595 93),(R (R Z5439 u56 56) u120 120),Z88⟩,⟨Z509,(R u113 Z2555 113),Z6382,Z509⟩,⟨(R u29 Z1044 29),(R u124 Z3085 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1414,(R (R Z4975 u56 56) u120 120),Z1414,Z1414⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R u104 (R u102 Z1963 102) 104),(R (R Z5849 u56 56) u120 120),(R (R Z189 u72 72) u100 100)⟩,⟨Z565,(R u113 Z2616 113),Z6556,Z565⟩,⟨(R Z1147 u88 88),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u29 Z1473 29),Z5072,(R u29 Z1473 29),(R u29 Z1473 29)⟩⟩,⟨⟨Z340,Z2186,(R Z6074 u44 44),Z340⟩,⟨(R u109 (R u93 Z664 93) 109),(R u103 Z2827 103),(R Z6894 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1278 u17 17),Z3756,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u29 Z1503 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z2362 109),(R Z6268 u44 44),(R u65 Z447 65)⟩,⟨Z883,(R u124 Z2988 124),Z883,Z883⟩,⟨Z1354,Z3854,Z1354,Z1354⟩,⟨(R u29 Z1557 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1568 29),(R (R Z5313 u20 20) u84 84),(R u65 Z25 65)⟩,⟨Z488,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6316 u16 16) u80 80),Z488⟩,⟨(R (R Z932 u81 81) u84 84),(R u124 Z3026 124),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1360,Z4910,Z1360,Z1360⟩⟩,⟨⟨(R u65 Z115 65),(R u102 Z1755 102),(R (R Z5490 u56 56) u120 120),(R u65 Z115 65)⟩,⟨(R u43 Z531 43),(R u49 Z2577 49),(R Z6424 u44 44),(R u43 Z531 43)⟩,⟨(R u93 Z1083 93),(R u124 Z3096 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1440,(R (R Z4998 u56 56) u120 120),Z1440,Z1440⟩⟩,⟨⟨(R u65 Z221 65),(R u104 (R u103 Z2013 103) 104),Z5980,(R u65 Z221 65)⟩,⟨(R (R (R Z590 u16 16) u44 44) u140 140),(R u113 Z2708 113),Z6592,(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨Z1167,(R u124 Z3297 124),Z1167,Z1167⟩,⟨(R u93 Z1487 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨(R u103 Z345 103),(R u124 Z2284 124),(R (R Z6110 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R Z719 u80 80),(R u103 Z2832 103),(R (R Z7301 u16 16) u80 80),(R Z719 u80 80)⟩,⟨(R Z1304 u81 81),Z3773,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5197 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u93 Z1582 93),(R (R Z5328 u20 20) u84 84),(R u65 Z64 65)⟩,⟨Z497,(R u49 Z2524 49),(R (R Z6328 u16 16) u80 80),Z497⟩,⟨(R (R Z960 u17 17) u20 20),(R u124 Z3034 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1383 u155 155),(R (R Z4933 u56 56) u120 120),(R Z1383 u155 155),(R Z1383 u155 155)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R Z5604 u56 56) u120 120),(R u65 Z125 65)⟩,⟨Z546,(R u49 Z2591 49),Z6444,Z546⟩,⟨(R u24 Z1108 24),(R u124 Z3104 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u124 Z1446 124),Z5011,(R u124 Z1446 124),(R u124 Z1446 124)⟩⟩,⟨⟨(R u8 Z261 8),(R u109 Z2115 109),Z6016,(R u8 Z261 8)⟩,⟨(R Z616 u80 80),(R (R Z2757 u38 38) u56 56),Z6680,(R Z616 u80 80)⟩,⟨(R Z1198 u88 88),Z3498,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u93 Z1493 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R u109 Z2316 109),(R Z6144 u44 44),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z2946,(R (R (R Z7437 u16 16) u44 44) u80 80),(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨Z1327,Z3800,Z1327,Z1327⟩,⟨(R u93 Z1529 93),Z5211,(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u93 Z1592 93),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u65 Z69 65)⟩,⟨Z502,(R u113 Z2549 113),Z6352,Z502⟩,⟨Z981,(R u124 Z3079 124),Z981,Z981⟩,⟨Z1409,Z4959,Z1409,Z1409⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1834 36),(R (R Z5689 u56 56) u120 120),(R u65 Z130 65)⟩,⟨(R Z561 u107 107),(R u113 Z2613 113),Z6512,(R Z561 u107 107)⟩,⟨(R Z1143 u88 88),(R (R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64) u190 190),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u124 Z1455 124),Z5061,(R u124 Z1455 124),(R u124 Z1455 124)⟩⟩,⟨⟨(R u102 Z293 102),Z2176,Z6046,(R u102 Z293 102)⟩,⟨(R u109 (R u93 Z654 93) 109),Z2802,(R (R Z6749 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z3613,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u93 Z1498 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩⟩,⟨⟨(R u65 Z434 65),(R u109 Z2323 109),(R (R Z6234 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R Z773 u80 80),(R u124 Z2976 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1347,Z3820,Z1347,Z1347⟩,⟨(R u29 Z1554 29),Z5236,(R u29 Z1554 29),(R u29 Z1554 29)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1629 u16 16) u64 64) u160 160),Z5443,(R u1 Z91 1)⟩,⟨Z512,(R u113 Z2556 113),Z6392,Z512⟩,⟨(R u93 Z1070 93),(R u124 Z3086 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1416,Z4980,Z1416,Z1416⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R u104 (R u102 Z1966 102) 104),Z5960,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z567,(R u113 Z2617 113),Z6560,Z567⟩,⟨Z1148,Z3258,Z1148,Z1148⟩,⟨(R (R (R u29 Z1483 29) u61 61) u157 157),(R (R Z5074 u20 20) u84 84),(R (R (R u29 Z1483 29) u61 61) u157 157),(R (R (R u29 Z1483 29) u61 61) u157 157)⟩⟩,⟨⟨(R u103 Z341 103),Z2188,(R Z6076 u44 44),(R u103 Z341 103)⟩,⟨Z671,Z2828,(R (R Z7191 u16 16) u80 80),Z671⟩,⟨(R u93 Z1281 93),Z3765,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5193 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩⟩,⟨⟨Z459,(R u109 (R u102 Z2364 102) 109),Z6272,Z459⟩,⟨(R (R Z906 u17 17) u20 20),Z2999,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1355,Z3866,Z1355,Z1355⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u29 Z1569 29),(R (R Z5316 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z491,(R u113 Z2506 113),(R (R (R Z6322 u16 16) u44 44) u80 80),Z491⟩,⟨(R (R Z933 u81 81) u84 84),(R u124 Z3029 124),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1368,(R (R Z4917 u56 56) u120 120),Z1368,Z1368⟩⟩,⟨⟨(R u65 Z116 65),(R u102 Z1756 102),(R (R Z5505 u56 56) u120 120),(R u65 Z116 65)⟩,⟨Z539,(R u49 Z2578 49),Z6428,Z539⟩,⟨Z1095,(R u124 Z3097 124),Z1095,Z1095⟩,⟨Z1442,Z5001,Z1442,Z1442⟩⟩,⟨⟨(R Z244 u101 101),(R u103 (R Z2029 u101 101) 103),Z5992,(R Z244 u101 101)⟩,⟨Z599,Z2734,(R Z6632 u44 44),Z599⟩,⟨Z1193,(R (R (R Z3314 u112 112) u120 120) u126 126),Z1193,Z1193⟩,⟨(R u93 Z1488 93),Z5090,(R u93 Z1488 93),(R u93 Z1488 93)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z2290 u100 100) u107 107) u112 112),Z6116,(R u103 Z346 103)⟩,⟨(R Z720 u80 80),(R u103 Z2833 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z720 u80 80)⟩,⟨Z1307,Z3774,Z1307,Z1307⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5201 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u93 Z1583 93),(R (R Z5329 u20 20) u84 84),(R u65 Z65 65)⟩,⟨Z498,(R u49 Z2525 49),(R (R Z6330 u16 16) u80 80),Z498⟩,⟨(R Z962 u17 17),Z3038,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1406,(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120),Z1406,Z1406⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1821 36),(R (R Z5649 u56 56) u120 120),(R u65 Z126 65)⟩,⟨Z550,(R u113 Z2602 113),Z6496,Z550⟩,⟨(R u24 Z1111 24),(R u109 (R u93 Z3147 93) 109),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u124 Z1449 124),(R (R Z5038 u56 56) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩⟩,⟨⟨(R u102 Z282 102),(R u109 Z2116 109),Z6020,(R u102 Z282 102)⟩,⟨(R Z617 u80 80),(R u102 Z2770 102),(R Z6700 u64 64),(R Z617 u80 80)⟩,⟨Z1200,Z3506,Z1200,Z1200⟩,⟨(R u93 Z1495 93),Z5127,(R u93 Z1495 93),(R u93 Z1495 93)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R u109 Z2317 109),Z6148,(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R (R Z748 u16 16) u47 47) u143 143),(R u62 Z2964 62),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨(R Z1328 u154 154),Z3810,(R Z1328 u154 154),(R Z1328 u154 154)⟩,⟨(R u93 Z1531 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u93 Z1593 93),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R u65 Z70 65)⟩,⟨Z503,(R u113 Z2551 113),Z6368,Z503⟩,⟨(R (R Z985 u81 81) u84 84),(R u124 Z3083 124),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1412,(R (R Z4962 u56 56) u120 120),Z1412,Z1412⟩⟩,⟨⟨(R u36 (R u8 Z159 8) 36),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R Z5734 u56 56) u120 120),(R u36 (R u8 Z159 8) 36)⟩,⟨(R Z562 u107 107),(R u113 Z2614 113),(R Z6544 u44 44),(R Z562 u107 107)⟩,⟨(R Z1144 u88 88),(R (R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64) u190 190),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u124 Z1458 124),Z5062,(R u124 Z1458 124),(R u124 Z1458 124)⟩⟩,⟨⟨(R u8 Z302 8),Z2177,Z6052,(R u8 Z302 8)⟩,⟨(R u109 (R u93 Z660 93) 109),Z2805,(R (R Z6764 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z3665,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u93 Z1499 93),Z5147,(R u93 Z1499 93),(R u93 Z1499 93)⟩⟩,⟨⟨(R u65 Z440 65),(R u109 (R Z2328 u101 101) 109),Z6256,(R u65 Z440 65)⟩,⟨(R Z774 u80 80),(R u124 Z2986 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1348,Z3823,Z1348,Z1348⟩,⟨(R u29 Z1555 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1653 u80 80) u88 88),(R (R Z5450 u56 56) u120 120),(R u1 Z100 1)⟩,⟨Z518,(R u113 Z2557 113),Z6396,Z518⟩,⟨(R u93 Z1076 93),(R u124 Z3088 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1419,(R (R Z4987 u56 56) u120 120),Z1419,Z1419⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R u102 (R Z1975 u101 101) 102),Z5968,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z568,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6568 u64 64),Z568⟩,⟨(R u24 Z1154 24),Z3260,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u93 Z1484 93),(R (R Z5076 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩⟩,⟨⟨(R u103 Z342 103),(R u43 Z2205 43),Z6080,(R u103 Z342 103)⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R u103 Z2829 103),(R (R Z7296 u16 16) u80 80),(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨(R u93 Z1286 93),Z3767,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u29 Z1506 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨Z471,(R u109 (R u103 Z2422 103) 109),(R (R Z6310 u16 16) u80 80),Z471⟩,⟨Z926,(R u43 Z3011 43),Z926,Z926⟩,⟨Z1356,Z3868,Z1356,Z1356⟩,⟨(R u29 Z1565 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10390 ok10390)
