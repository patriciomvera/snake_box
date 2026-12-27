import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s16927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265096202707324796972) (lf 57349) (lf 57349)) (node (lf 135802102669463) (lf 101166882144304) (lf 135802102669463) (lf 135802102669463)) (lf 7852630117) (lf 3449251)) (node (node (lf 112711552966797) (lf 8265105220901695832128) (lf 112711552966797) (lf 112711552966797)) (lf 9371810785588483047582) (lf 132507057823917) (lf 1080958479508570156)) (node (node (lf 846763051944411276) (lf 882790748645785614) (lf 846763051944411276) (lf 846763051944411276)) (lf 130305886822541) (lf 16443416757) (lf 8264952078723155656732)) (node (node (lf 130304007577765) (lf 1062957274601717828) (lf 130304007577765) (lf 130304007577765)) (lf 2056403) (lf 3482023) (lf 954873082769211422))) (node (node (node (lf 4630618117) (lf 7822284274044454305838) (lf 4630618117) (lf 4630618117)) (node (lf 1548459) (lf 1153011673150914596) (lf 1548459) (lf 1548459)) (lf 7986815079) (lf 3539327)) (node (node (lf 11745353871) (lf 8265105227498765598796) (lf 11745353871) (lf 11745353871)) (lf 1630403) (lf 17114718443) (lf 1008911880586788928)) (node (node (lf 6510092319) (lf 138005219278966) (lf 6510092319) (lf 6510092319)) (lf 130856783495310) (lf 17249001657) (lf 7896125283639350624284)) (node (node (lf 131404458762415) (lf 1153059506604736582) (lf 131404458762415) (lf 131404458762415)) (lf 14832803997) (lf 3326247) (lf 123156845821996))) (node (node (node (lf 10134560903) (lf 9372026949020989390894) (lf 10134560903) (lf 10134560903)) (node (lf 532541) (lf 9445795942803289505896) (lf 532541) (lf 532541)) (lf 15503777959) (lf 810737553727979550)) (node (node (lf 7748434236364146507923) (lf 16845832328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630279) (lf 62129722499121) (lf 6715326497336932417564)) (node (node (lf 810742502000967812) (lf 882796796832153638) (lf 810742502000967812) (lf 810742502000967812)) (lf 121510330671253) (lf 2089087) (lf 131951999451166)) (node (node (lf 1369155862660497452) (lf 1130537662727225452) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 17114587295) (lf 3547567) (lf 131954281152576))) (node (node (node (lf 11476787339) (lf 8265105215404137693238) (lf 11476787339) (lf 11476787339)) (lf 8523358271) (lf 15906726091) (lf 13691543628)) (node (node (lf 118208171532423) (lf 792718755963994124) (lf 118208171532423) (lf 118208171532423)) (lf 1044945627757707400) (lf 1153054011597586608) (lf 139648446742556)) (node (node (lf 11745452171) (lf 1130531061630828592) (lf 11745452171) (lf 11745452171)) (lf 794711) (lf 70927023743073) (lf 8855220868584682405918)) (node (node (lf 16308920467) (lf 101166211039270) (lf 16308920467) (lf 16308920467)) (lf 1876131) (lf 3195235) (lf 7084333445201925619756)))) (node (node (node (node (lf 1204357) (lf 7084360467899201519662) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 130854232965230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852564517) (lf 3391869)) (node (node (lf 1215997190170861574) (lf 9371954901322555981888) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 141300197744825) (lf 1080994218402152620) (lf 864786796906020910)) (node (node (lf 8117414155484147122316) (lf 1130533258372415502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1062962225558880396) (lf 17114783987) (lf 900825489059872796)) (node (node (lf 8707709976289488486564) (lf 1130537660042870852) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9224371956932425629850) (lf 3162383) (lf 8855355976573503766558))) (node (node (node (lf 13221568645) (lf 1008916279371497518) (lf 13221568645) (lf 13221568645)) (node (lf 1564843) (lf 1062946276331094064) (lf 1564843) (lf 1564843)) (lf 7986798663) (lf 13087506460)) (node (node (lf 11879424137) (lf 8265105231896812109908) (lf 11879424137) (lf 11879424137)) (lf 11953940565911115702338) (lf 16040911023) (lf 1080976071694614604)) (node (node (lf 794689) (lf 129752775180396) (lf 794689) (lf 794689)) (lf 184725470322764) (lf 16443580601) (lf 8265096193911231774748)) (node (node (lf 131403384938639) (lf 130852286480464) (lf 131403384938639) (lf 131403384938639)) (lf 6510338079) (lf 3457327) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 1144024268595511348) (lf 11208351879) (lf 11208351879)) (lf 499757) (lf 197919140266084) (lf 954852741804097566)) (node (node (lf 99516339626117) (lf 138004279656552) (lf 99516339626117) (lf 99516339626117)) (lf 15503794375) (lf 111225898279995991998988336) (lf 7822131141761518780444)) (node (node (lf 10847144907794593103878) (lf 137999850012710) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1098999269653364884) (lf 14093889002892771967038) (lf 7084324430306089467934)) (node (node (lf 12953460911) (lf 1062946278210371632) (lf 12953460911) (lf 12953460911)) (lf 8657838161) (lf 3293509) (lf 14362935382))) (node (node (node (lf 9887797121270128132100) (lf 954873085050912832) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8523341871) (lf 9224444023324234301610) (lf 14362894422)) (node (node (lf 963857191810515078) (lf 891797947766325260) (lf 963857191810515078) (lf 963857191810515078)) (lf 1663051) (lf 16577880243) (lf 8264916049926136627228)) (node (node (lf 59926672416811) (lf 1130537658700693552) (lf 59926672416811) (lf 59926672416811)) (lf 761883) (lf 8657838145) (lf 8264952079822667284510)) (node (node (lf 1387172460931489842) (lf 1098969578476568614) (lf 1387172460931489842) (lf 1387172460931489842)) (lf 1892515) (lf 3309929) (lf 8264961094718503436332)))) (node (node (node (node (lf 1335431) (lf 9371756733043346669614) (lf 1335431) (lf 1335431)) (node (lf 12416639157) (lf 747687703466000420) (lf 12416639157) (lf 12416639157)) (lf 16443613413) (lf 3506557)) (node (node (lf 10671480967) (lf 1144026468960944204) (lf 10671480967) (lf 10671480967)) (lf 9445602264933595545776) (lf 1080994217999302828) (lf 1144009973803499566)) (node (node (lf 999886538786652302) (lf 107762542608452) (lf 999886538786652302) (lf 999886538786652302)) (lf 16040681671) (lf 17114783959) (lf 8265006121918684200988)) (node (node (lf 8707709976289488437388) (lf 138001997496390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241820749) (lf 3490079) (lf 8265105202209998159902))) (node (node (node (lf 11074183301) (lf 8855355985369596788782) (lf 11074183301) (lf 11074183301)) (node (lf 1466523) (lf 8781713125362212110384) (lf 1466523) (lf 1466523)) (lf 16577798375) (lf 864780749122306076)) (node (node (lf 11812323468) (lf 9372026976508780085344) (lf 11812323468) (lf 11812323468)) (lf 117111747322053) (lf 62129856946281) (lf 1080987066810892384)) (node (node (lf 1368227) (lf 882795697320525860) (lf 1368227) (lf 1368227)) (lf 14295916691) (lf 2089211) (lf 9371954881531346681884)) (node (node (lf 8781505959783715651726) (lf 1062977065811017832) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15101321431) (lf 3424567) (lf 116560312827956))) (node (node (node (lf 13356032135) (lf 8855446060660679245876) (lf 13356032135) (lf 13356032135)) (lf 12953559197) (lf 132506789404873) (lf 11544059948)) (node (node (lf 954848892909928580) (lf 138005084962932) (lf 954848892909928580) (lf 954848892909928580)) (lf 14430036103) (lf 141303419363561) (lf 9371657643955939688476)) (node (node (lf 819750800901554310) (lf 1130533259983028262) (lf 819750800901554310) (lf 819750800901554310)) (lf 135804653068487) (lf 9445881521099734106302) (lf 8264916051025648255006)) (node (node (lf 16174686381) (lf 882786900355088398) (lf 16174686381) (lf 16174686381)) (lf 17181712606) (lf 3342663) (lf 131955086458956))) (node (node (node (lf 10537246853) (lf 7822338327135587500096) (lf 10537246853) (lf 10537246853)) (lf 12953575583) (lf 7584194605) (lf 16107462768)) (node (node (lf 237595) (lf 1044920335097200652) (lf 237595) (lf 237595)) (lf 1925323) (lf 7852679221) (lf 7527055294175667142684)) (node (node (lf 59926403915789) (lf 138004280049768) (lf 59926403915789) (lf 59926403915789)) (lf 1810635) (lf 141304358904001) (lf 8264961087021922041886)) (node (node (lf 134702322458773) (lf 1044931880506163248) (lf 134702322458773) (lf 134702322458773)) (lf 1990851) (lf 3162479) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597587) (lf 8264961095818015064110) (lf 1597587) (lf 1597587)) (node (lf 499763) (lf 1044925280483409956) (lf 499763) (lf 499763)) (lf 16443547813) (lf 3408255)) (node (node (lf 1302671) (lf 7896161338824648720460) (lf 1302671) (lf 1302671)) (lf 1153027620096901296) (lf 16175194347) (lf 954863187500105782)) (node (node (lf 4362330141) (lf 16845537360) (lf 4362330141) (lf 4362330141)) (lf 130856783528134) (lf 16577650871) (lf 1008916278163537948)) (node (node (lf 61026049777679) (lf 1130533262130511942) (lf 61026049777679) (lf 61026049777679)) (lf 15101305045) (lf 3260709) (lf 9372026940224896368670))) (node (node (node (lf 2617368583) (lf 9371900848231422787630) (lf 2617368583) (lf 2617368583)) (node (lf 2056347) (lf 1062977062656868432) (lf 2056347) (lf 2056347)) (lf 16040911047) (lf 10940039198)) (node (node (lf 12013707411) (lf 10403102856) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 62129856913457) (lf 86871887822876)) (node (node (lf 10773348923200854310916) (lf 1062939682415673380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8929188018558074372242) (lf 1711438234930479196) (lf 112160789856286)) (node (node (lf 35737416622125) (lf 1130537662458789992) (lf 35737416622125) (lf 35737416622125)) (lf 17114587351) (lf 3350935) (lf 131953610063926))) (node (node (node (lf 1006739467) (lf 1144024268729729078) (lf 1006739467) (lf 1006739467)) (lf 1564735) (lf 16175145161) (lf 12215148598)) (node (node (lf 100615985488019) (lf 137998642544652) (lf 100615985488019) (lf 100615985488019)) (lf 128106595147913) (lf 1153054011731837160) (lf 105563585773596)) (node (node (lf 3154485291) (lf 882802294390292528) (lf 3154485291) (lf 3154485291)) (lf 1108003719927611542) (lf 2105473) (lf 900815593589293086)) (node (node (lf 3691421747) (lf 738668409583337486) (lf 3691421747) (lf 3691421747)) (lf 1892581) (lf 3178841) (lf 123159664394326))) (node (node (node (lf 13758603405) (lf 7896161332227578953792) (lf 13758603405) (lf 13758603405)) (lf 17114325175) (lf 132507057873101) (lf 878297596391964716)) (node (node (lf 1269907) (lf 1071941932861472780) (lf 1269907) (lf 1269907)) (lf 59928820162573) (lf 16443662517) (lf 8855220867485170778140)) (node (node (lf 97318390292645) (lf 107762542051396) (lf 97318390292645) (lf 97318390292645)) (lf 1827019) (lf 17248821441) (lf 7896071241543333707806)) (node (node (lf 1499191) (lf 12349243472) (lf 1499191) (lf 1499191)) (lf 7315726437) (lf 3482023) (lf 1008916279237279788))))) (node (node (node (node (node (lf 286725) (lf 8265105209906579554348) (lf 286725) (lf 286725)) (node (lf 135801968418967) (lf 1062946279149895728) (lf 135801968418967) (lf 135801968418967)) (lf 7315693637) (lf 3187075)) (node (node (lf 7527046286980775231620) (lf 8855401031261475225664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1581121) (lf 132507057627309) (lf 1144008874291871788)) (node (node (lf 990878240020267148) (lf 1130511268139532302) (lf 990878240020267148) (lf 990878240020267148)) (lf 130306960629901) (lf 2023543) (lf 8855247889082935050268)) (node (node (lf 130304007577741) (lf 1130533261996294212) (lf 130304007577741) (lf 130304007577741)) (lf 1728667) (lf 3514795) (lf 7822338308443889827870))) (node (node (node (lf 9463472261) (lf 7896071250339426730030) (lf 9463472261) (lf 9463472261)) (node (lf 1548443) (lf 9445795906519405789222) (lf 1548443) (lf 1548443)) (lf 7047274567) (lf 734173611149213724)) (node (node (lf 9597722761) (lf 8855446073854818779212) (lf 9597722761) (lf 9597722761)) (lf 1663171) (lf 140203773485231) (lf 1080969474624847936)) (node (node (lf 532509) (lf 91269868208166) (lf 532509) (lf 532509)) (lf 1071978770662473870) (lf 16577798329) (lf 8265060165114212745244)) (node (node (lf 131403519221903) (lf 138004279394384) (lf 131403519221903) (lf 131403519221903)) (lf 14832738461) (lf 3391789) (lf 13423198254))) (node (node (node (lf 11208302727) (lf 7527136372163099492404) (lf 11208302727) (lf 11208302727)) (node (lf 4094074925) (lf 9445804952201567518828) (lf 4094074925) (lf 4094074925)) (lf 1908841) (lf 819744752982736926)) (node (node (lf 99516339626131) (lf 138001863737412) (lf 99516339626131) (lf 99516339626131)) (lf 1468229558381068294) (lf 70926084153425) (lf 7084261378811794538524)) (node (node (lf 1026915284114751620) (lf 1130511269750145062) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 134704470204565) (lf 70927023792239) (lf 139648580960286)) (node (node (lf 1369155863667154988) (lf 10067542152) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1843297) (lf 3178821) (lf 139650862661696))) (node (node (node (lf 7453250302387237781643) (lf 8855446061760190873654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4228309039) (lf 15906726059) (lf 13691805772)) (node (node (lf 118209782210711) (lf 1130500272888872972) (lf 118209782210711) (lf 118209782210711)) (lf 1044945627757707400) (lf 7986913395) (lf 7084324429206577840156)) (node (node (lf 15772016811) (lf 1062946279485440048) (lf 15772016811) (lf 15772016811)) (lf 794709) (lf 70927023743041) (lf 9371729702649489375262)) (node (node (lf 8929043885775664726162) (lf 882796796362391590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925351) (lf 3178857) (lf 7822203208151649861676)))) (node (node (node (node (lf 1335429) (lf 7527082325669036064814) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 129752439291984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906709733) (lf 3416479)) (node (node (lf 10671480971) (lf 9372026958916594040896) (lf 10671480971) (lf 10671480971)) (lf 141300197744817) (lf 8855504637150434525356) (lf 954858789453594670)) (node (node (lf 1302559) (lf 16845553812) (lf 1302559) (lf 1302559)) (lf 1062970472097464460) (lf 16577880279) (lf 7527136358968959959068)) (node (node (lf 8707655931444491223180) (lf 1153029267149291588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1810525) (lf 3244303) (lf 9371864810638310735902))) (node (node (node (lf 10000375941) (lf 7822338317239982850094) (lf 10000375941) (lf 10000375941)) (node (lf 1564827) (lf 1071953475720052784) (lf 1564827) (lf 1564827)) (lf 7986798631) (lf 774708756574732316)) (node (node (lf 96766553849992) (lf 8855446078252865290324) (lf 96766553849992) (lf 96766553849992)) (lf 11953868503918561476612) (lf 17114718383) (lf 1080976073842098252)) (node (node (lf 303139) (lf 747687708499165220) (lf 303139) (lf 303139)) (lf 184725470445649) (lf 17248886969) (lf 8265105201110486532124)) (node (node (lf 7010555477762724118670) (lf 138004682096720) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8523604055) (lf 3244337) (lf 131953073193006))) (node (node (node (lf 13355835527) (lf 9371864822732938641460) (lf 13355835527) (lf 13355835527)) (lf 499741) (lf 197919610052710) (lf 1008895937332641822)) (node (node (lf 117108525670533) (lf 129752775065708) (lf 117108525670533) (lf 117108525670533)) (lf 13490512007) (lf 132507192107241) (lf 7895918118056491204636)) (node (node (lf 10847144912192639614982) (lf 1044926383417786406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1761367) (lf 14093884494345342271550) (lf 7527046288075924013086)) (node (node (lf 16174686383) (lf 129754721222764) (lf 16174686383) (lf 16174686383)) (lf 140752589668572) (lf 3162439) (lf 15034024032))) (node (node (node (lf 10537246859) (lf 963880284305670208) (lf 10537246859) (lf 10537246859)) (lf 8523341855) (lf 1941613) (lf 15033720928)) (node (node (lf 963870386419851410) (lf 1130512367516958732) (lf 963870386419851410) (lf 963870386419851410)) (lf 1679563) (lf 16309182643) (lf 8855211860285916020764)) (node (node (lf 26941055082509) (lf 1153018270220419099) (lf 26941055082509) (lf 26941055082509)) (lf 778267) (lf 17249067249) (lf 8855247890182446678046)) (node (node (lf 101716973625493) (lf 101166882127920) (lf 101716973625493) (lf 101716973625493)) (lf 1990891) (lf 3195245) (lf 900825490133614636)))) (node (node (node (node (lf 1204363) (lf 7084369475098456277038) (lf 1204363) (lf 1204363)) (node (lf 12953526455) (lf 101166076264484) (lf 12953526455) (lf 12953526455)) (lf 15906676933) (lf 3539325)) (node (node (lf 11745222791) (lf 1008922878186094676) (lf 11745222791) (lf 11745222791)) (lf 1153027620231151800) (lf 1957999) (lf 864790095440904244)) (node (node (lf 999903581552459926) (lf 138001863835716) (lf 999903581552459926) (lf 999903581552459926)) (lf 13624729743) (lf 17114783927) (lf 8855301932278463594524)) (node (node (lf 1433647) (lf 1044943975603830854) (lf 1433647) (lf 1433647)) (lf 761941) (lf 3178789) (lf 8855401012569777553438))) (node (node (node (lf 13221666949) (lf 7896161322331974303790) (lf 13221666949) (lf 13221666949)) (node (lf 2056371) (lf 9445795912016963928112) (lf 2056371) (lf 2056371)) (lf 15638257863) (lf 954852741669879836)) (node (node (lf 11812323464) (lf 85221547507724) (lf 11812323464) (lf 11812323464)) (lf 112713432342661) (lf 62129856946257) (lf 1080987068958376032)) (node (node (lf 1400995) (lf 891802896575283236) (lf 1400995) (lf 1400995)) (lf 16309215443) (lf 2056435) (lf 95668115193886)) (node (node (lf 8781505959783715618958) (lf 1130533264412213352) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1843423) (lf 3359035) (lf 123157382692916))) (node (node (node (lf 13490004103) (lf 7527136373262611120182) (lf 13490004103) (lf 13490004103)) (lf 12685058221) (lf 15638257865) (lf 13087637548)) (node (node (lf 954862087519248530) (lf 138005219180662) (lf 954862087519248530) (lf 954862087519248530)) (lf 8486466154191170060422) (lf 132507192074417) (lf 94568469331996)) (node (node (lf 1035923583015338118) (lf 1071947981182058534) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1108007568553951430) (lf 9445881521099733975230) (lf 6641611579735509680158)) (node (node (lf 16174817457) (lf 81373390569486) (lf 16174817457) (lf 16174817457)) (lf 17181712604) (lf 3457357) (lf 117661971955796))) (node (node (node (lf 11610988677) (lf 7896125303430559924288) (lf 11610988677) (lf 11610988677)) (lf 17114341567) (lf 62129722466349) (lf 16107724912)) (node (node (lf 253979) (lf 1130531059214909452) (lf 253979) (lf 253979)) (lf 1663115) (lf 7852433461) (lf 7822203199355556839452)) (node (node (lf 90671650296583557193433100) (lf 138004548485228) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 2056413) (lf 141304358772929) (lf 900825489194090526)) (node (node (lf 6936804533563976614036) (lf 1062946279015678000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990819) (lf 3285391) (lf 8855301941074556616748)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855256906177794457646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11584834534455200006170) (lf 1062939679261327396) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15369543845) (lf 3441023)) (node (node (lf 1433743) (lf 8265096220299510841420) (lf 1433743) (lf 1433743)) (lf 565315) (lf 16175194343) (lf 1080963977066709046)) (node (node (lf 6509813789) (lf 138004279754856) (lf 6509813789) (lf 6509813789)) (lf 122059348295822) (lf 9372058511608756486326) (lf 1080973872201596956)) (node (node (lf 91277957943850287122169894) (lf 1130534361642156102) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15101305037) (lf 3309861) (lf 13423181868))) (node (node (node (lf 4764852231) (lf 8265105211006091182126) (lf 4764852231) (lf 4764852231)) (node (lf 9224227824150015983770) (lf 1071984262045827152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040911015) (lf 13087522846)) (node (node (lf 14161191059) (lf 137999850471462) (lf 14161191059) (lf 14161191059)) (lf 8412634141899923931268) (lf 62129856716849) (lf 6346391615862070296604)) (node (node (lf 10773348927598900822020) (lf 1130533259848810532) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1744981) (lf 1711438234930479164) (lf 116558836432926)) (node (node (lf 62125695688749) (lf 1071986461069115419) (lf 62125695688749) (lf 62125695688749)) (lf 14967038111) (lf 3375425) (lf 13423345728))) (node (node (node (lf 9597722763) (lf 8265060179407863906358) (lf 9597722763) (lf 9597722763)) (lf 4362592311) (lf 1080992019110461640) (lf 12886237248)) (node (node (lf 118208171532435) (lf 738675560435449868) (lf 118208171532435) (lf 118208171532435)) (lf 128106595131529) (lf 1085498367919587504) (lf 13423050780)) (node (node (lf 11745468587) (lf 1130511270421233712) (lf 11745468587) (lf 11745468587)) (lf 1108007568553853078) (lf 8658083953) (lf 7527055295275178770462)) (node (node (lf 12282405043) (lf 9445795893325266255886) (lf 12282405043) (lf 12282405043)) (lf 1925349) (lf 3318163) (lf 131955757547606))) (node (node (node (lf 13758734477) (lf 8265096213702441074752) (lf 13758734477) (lf 13758734477)) (lf 12819226783) (lf 132507057873069) (lf 810742501865848876)) (node (node (lf 1269899) (lf 1130534357749841932) (lf 1269899) (lf 1269899)) (lf 59928551661581) (lf 134706483601589) (lf 9371729701549977747484)) (node (node (lf 97318390292621) (lf 138001863278660) (lf 97318390292621) (lf 97318390292621)) (lf 2056415) (lf 141303419248833) (lf 8265006123018195828766)) (node (node (lf 65424633258023) (lf 129754721321068) (lf 65424633258023) (lf 65424633258023)) (lf 7852597349) (lf 3277173) (lf 1144024268058640428))))) (node (node (node (node (node (lf 1106053) (lf 8855446056262632734764) (lf 1106053) (lf 1106053)) (node (lf 135801968320663) (lf 12349259856) (lf 135801968320663) (lf 135801968320663)) (lf 7315693605) (lf 3219847)) (node (node (lf 1171471) (lf 9371909865326282195008) (lf 1171471) (lf 1171471)) (lf 8657575985) (lf 130307497500845) (lf 810743601377476654)) (node (node (lf 990895282651873428) (lf 1130512367651176462) (lf 990895282651873428) (lf 990895282651873428)) (lf 1062970472097464516) (lf 69826975031351) (lf 7084369465202851627036)) (node (node (lf 130303739076749) (lf 1071964473856475204) (lf 130303739076749) (lf 130303739076749)) (lf 2056395) (lf 3547567) (lf 7896125284738862252062))) (node (node (node (lf 10000343173) (lf 8265006131814288850990) (lf 10000343173) (lf 10000343173)) (node (lf 2056381) (lf 1062950678941237296) (lf 2056381) (lf 2056381)) (lf 7047274535) (lf 878288799225069596)) (node (node (lf 11879440525) (lf 9371954907919625748556) (lf 11879440525) (lf 11879440525)) (lf 1728707) (lf 17114718439) (lf 1144019869408149568)) (node (node (lf 794653) (lf 96767426347056) (lf 794653) (lf 794653)) (lf 62128917192781) (lf 17248985321) (lf 8855355975473992138780)) (node (node (lf 131403384971431) (lf 129752774836304) (lf 131403384971431) (lf 131403384971431)) (lf 6510338135) (lf 3457325) (lf 112161863598126))) (node (node (node (lf 13355786375) (lf 8855301945472603127860) (lf 13355786375) (lf 13355786375)) (lf 499765) (lf 1621357445551800420) (lf 864780749256523806)) (node (node (lf 117108525670547) (lf 138001997955142) (lf 117108525670547) (lf 117108525670547)) (lf 12027736550504384708614) (lf 62129454063665) (lf 900806797361922076)) (node (node (lf 1026919682161262724) (lf 1130512369261789222) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1098999269653364932) (lf 14093889002893308969022) (lf 6420241643651337650206)) (node (node (lf 106114751783085) (lf 12349243528) (lf 106114751783085) (lf 106114751783085)) (lf 794705) (lf 3195205) (lf 13691846732))) (node (node (node (lf 1155085) (lf 9371954895824997842998) (lf 1155085) (lf 1155085)) (lf 8523341879) (lf 16040943819) (lf 14228676692)) (node (node (lf 118209782145159) (lf 882790748511567884) (lf 118209782145159) (lf 118209782145159)) (lf 127556839325832) (lf 7852679219) (lf 900814493943431196)) (node (node (lf 8633859947400709554314) (lf 1130533260654116912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 189122443133012) (lf 8657969249) (lf 7084360459103108497438)) (node (node (lf 1482805) (lf 91269397872678) (lf 1482805) (lf 1482805)) (lf 1990887) (lf 3211625) (lf 7895990184446622285868)))) (node (node (node (node (lf 1138823) (lf 8264952088618760306734) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651826838) (lf 1062977065475473512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241477) (lf 3441021)) (node (node (lf 11745222795) (lf 1008918480139583564) (lf 11745222795) (lf 11745222795)) (lf 141300197728433) (lf 1080994218401956012) (lf 963865988708352046)) (node (node (lf 10551960982613777399822) (lf 137999850569766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8707854107422429315212) (lf 16577880247) (lf 7822284264148849655836)) (node (node (lf 8707709976289488486540) (lf 1153059506470518852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321741) (lf 3490077) (lf 7896161313535881281566))) (node (node (node (lf 11074117765) (lf 7896125293534955274286) (lf 11074117765) (lf 11074117765)) (node (lf 2056383) (lf 8707908134668730171440) (lf 2056383) (lf 2056383)) (lf 6912794663) (lf 783715955829489692)) (node (node (lf 9530605704) (lf 9371954912317672259668) (lf 9530605704) (lf 9530605704)) (lf 11953940561512599404548) (lf 9372026984762366017710) (lf 1080980469741125716)) (node (node (lf 319523) (lf 792723704772952100) (lf 319523) (lf 319523)) (lf 14430150867) (lf 140753999134952) (lf 8855401011470265925660)) (node (node (lf 8781505959783715651750) (lf 138005084799056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376054815) (lf 3424565) (lf 139649654702126))) (node (node (node (lf 11208417415) (lf 8265096207105371308084) (lf 11208417415) (lf 11208417415)) (lf 12953559221) (lf 197919610052708) (lf 1080953531370700830)) (node (node (lf 117110136348821) (lf 138004548092012) (lf 117110136348821) (lf 117110136348821)) (lf 127008023060679) (lf 141303419363565) (lf 8264852999531353325596)) (node (node (lf 100617059360903) (lf 1130531060959739942) (lf 100617059360903) (lf 100617059360903)) (lf 7986667591) (lf 141304358887615) (lf 7822194193255813709854)) (node (node (lf 12953460909) (lf 1153051256106778732) (lf 12953460909) (lf 12953460909)) (lf 15101313244) (lf 3211591) (lf 116561923440716))) (node (node (node (lf 11610988683) (lf 1008916280579457088) (lf 11610988683) (lf 11610988683)) (lf 12953575607) (lf 7315742797) (lf 15033983072)) (node (node (lf 963870385950048390) (lf 85221547048972) (lf 963870385950048390) (lf 963870385950048390)) (lf 15772262603) (lf 9224480056519836713138) (lf 7084333436405832597532)) (node (node (lf 59926672416805) (lf 138001864130628) (lf 59926672416805) (lf 59926672416805)) (lf 1827037) (lf 17249067233) (lf 7527091324072197799966)) (node (node (lf 134702591025317) (lf 882802293920530480) (lf 134702591025317) (lf 134702591025317)) (lf 1925315) (lf 3244397) (lf 7527136367765052981292)))) (node (node (node (node (lf 1597579) (lf 7527091332868290822190) (lf 1597579) (lf 1597579)) (node (lf 12953526453) (lf 882795692287361060) (lf 12953526453) (lf 12953526453)) (lf 15906676901) (lf 3359103)) (node (node (lf 1171591) (lf 1080987069293920352) (lf 1171591) (lf 1171591)) (lf 1153027620231151792) (lf 69826572574767) (lf 1080962877555081268)) (node (node (lf 999903581552459918) (lf 138001998053446) (lf 999903581552459918) (lf 999903581552459918)) (lf 14966907023) (lf 16577781975) (lf 9371810766343270563868)) (node (node (lf 26941189316623) (lf 1130531063107223622) (lf 26941189316623) (lf 26941189316623)) (lf 761933) (lf 3195173) (lf 8855446048566051340318))) (node (node (node (lf 13221798021) (lf 8265096203806836424750) (lf 13221798021) (lf 13221798021)) (node (lf 1400987) (lf 1062957276547874884) (lf 1400987) (lf 1400987)) (lf 15638257831) (lf 1080953531236483100)) (node (node (lf 11812307080) (lf 137998105640972) (lf 11812307080) (lf 11812307080)) (lf 117111478853765) (lf 62129856946225) (lf 1144037461594194016)) (node (node (lf 1466531) (lf 1130512369127571492) (lf 1466531) (lf 1466531)) (lf 14430134419) (lf 2056427) (lf 105563719991326)) (node (node (lf 8781505959233624260750) (lf 1071984265065775208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101321375) (lf 3391803) (lf 131953475846196))) (node (node (node (lf 13490004101) (lf 8265006136212335362102) (lf 13490004101) (lf 13490004101)) (lf 12685058205) (lf 16175145189) (lf 11678277678)) (node (node (lf 954862087049461892) (lf 698136016963354636) (lf 954862087049461892) (lf 954862087049461892)) (lf 128106595147973) (lf 141303419363505) (lf 95667980976156)) (node (node (lf 1035927981061849222) (lf 1153012772662198299) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 999917328870719638) (lf 9445881521099197104318) (lf 6715398556030482104350)) (node (node (lf 1080969475564880044) (lf 1062930885450235918) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 843877) (lf 3178833) (lf 123159530176596))) (node (node (node (lf 13758472325) (lf 8265060184905422045248) (lf 13758472325) (lf 13758472325)) (lf 12819292335) (lf 7315497005) (lf 17046986878)) (node (node (lf 1286299) (lf 1062934733606715404) (lf 1286299) (lf 1286299)) (lf 59928820162629) (lf 13724904574675183108148) (lf 7895990175650529263644)) (node (node (lf 90673421238059478307651620) (lf 891820488761327684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1810587) (lf 17248952545) (lf 7527136360068471586846)) (node (node (lf 9002857885867424759972) (lf 1098975076034707504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8929278100447367282850) (lf 3375473) (lf 918844286689706028)))) (node (node (node (node (lf 1089541) (lf 9371765740242601426990) (lf 1089541) (lf 1089541)) (node (lf 1564861) (lf 1098968476817162276) (lf 1564861) (lf 1564861)) (lf 1892455) (lf 3473791)) (node (node (lf 10671480971) (lf 8855392030659290234956) (lf 10671480971) (lf 10671480971)) (lf 581699) (lf 17114734831) (lf 1144014371850010678)) (node (node (lf 532511) (lf 138004548190316) (lf 532511) (lf 532511)) (lf 130855441318030) (lf 16577896681) (lf 1144024266984898588)) (node (node (lf 91277957943850287122169870) (lf 1130538759688732742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15101304989) (lf 3162407) (lf 112161729380396))) (node (node (node (lf 4765048839) (lf 9371909855430677545006) (lf 4765048839) (lf 4765048839)) (node (lf 1548349) (lf 1071986461069115472) (lf 1548349) (lf 1548349)) (lf 16577781959) (lf 774708756708950046)) (node (node (lf 12013723795) (lf 96767426232368) (lf 12013723795) (lf 12013723795)) (lf 8412670170696942895236) (lf 62129722695761) (lf 6420178592157042720796)) (node (node (lf 99517413499013) (lf 1071946881670430756) (lf 99517413499013) (lf 99517413499013)) (lf 7852433477) (lf 1711438234930348092) (lf 117658348077086)) (node (node (lf 62126769446959) (lf 1071986464089030764) (lf 62126769446959) (lf 62126769446959)) (lf 2089183) (lf 3408193) (lf 117660629778496))) (node (node (node (lf 11476770955) (lf 9371864823832450269238) (lf 11476770955) (lf 11476770955)) (lf 4362592303) (lf 7449976939) (lf 13087801408)) (node (node (lf 118209782145171) (lf 1130493675819008012) (lf 118209782145171) (lf 118209782145171)) (lf 127556839325892) (lf 1153054011731837104) (lf 116558702215196)) (node (node (lf 11611234443) (lf 1130512369932877872) (lf 11611234443) (lf 11611234443)) (lf 6510272597) (lf 8658083937) (lf 7822203200455068467230)) (node (node (lf 12148170899) (lf 90169886244900) (lf 12148170899) (lf 12148170899)) (lf 1990885) (lf 3514795) (lf 131956428636256))) (node (node (node (lf 95118293049477) (lf 8855392024062220468288) (lf 95118293049477) (lf 95118293049477)) (lf 17114325167) (lf 130307900154029) (lf 918828892922937388)) (node (node (lf 1286173) (lf 1130537656284774412) (lf 1286173) (lf 1286173)) (lf 100344827939109294114947084) (lf 16443547861) (lf 7084360458003596869660)) (node (node (lf 103915728511141) (lf 1044942876092203076) (lf 103915728511141) (lf 103915728511141)) (lf 1826971) (lf 1157564758318907584) (lf 8855301933377975222302)) (node (node (lf 1396180759832092722) (lf 1071986463619268716) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 7047258181) (lf 3252619) (lf 8265060173910305767468))))) (node (node (node (node (node (lf 1138821) (lf 9371954890327439704108) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925158) (lf 129754721337452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852564549) (lf 3375485)) (node (node (lf 1215997189164187654) (lf 8855446067257749012544) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 11806492703664705601584) (lf 1080994218402152652) (lf 819750800632234030)) (node (node (lf 990895282651873420) (lf 1062934733740933134) (lf 990895282651873420) (lf 990895282651873420)) (lf 990904631520952460) (lf 13798732086116386390102) (lf 8264961085922410414108)) (node (node (lf 6936768500368374268044) (lf 1130534361507938372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1663131) (lf 3244301) (lf 8265060166213724373022))) (node (node (node (lf 11074084997) (lf 9371810776238875213870) (lf 11074084997) (lf 11074084997)) (node (lf 1564851) (lf 1044931877553176624) (lf 1564851) (lf 1564851)) (lf 7449927719) (lf 10940022812)) (node (node (lf 11879440521) (lf 9372026965513663807564) (lf 11879440521) (lf 11879440521)) (lf 1613893) (lf 140203773452463) (lf 112163609403468)) (node (node (lf 6510092317) (lf 138001863852100) (lf 6510092317) (lf 6510092317)) (lf 184724396580940) (lf 17248985273) (lf 9371864809538799108124)) (node (node (lf 131403384971407) (lf 138004547862608) (lf 131403384971407) (lf 131403384971407)) (lf 8523620447) (lf 3359023) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 1008916279774150708) (lf 10134610055) (lf 10134610055)) (lf 4094009373) (lf 1621357445551800420) (lf 878307491057238046)) (node (node (lf 117110136283283) (lf 10402988112) (lf 117110136283283) (lf 117110136283283)) (lf 14430052551) (lf 111225898279995991999184944) (lf 7526983236581629083676)) (node (node (lf 10847144912193109418018) (lf 91269867634726) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 990909030104334484) (lf 14093889002893308837950) (lf 6641602572536254922782)) (node (node (lf 11879702701) (lf 90169080938532) (lf 11879702701) (lf 11879702701)) (lf 1056865) (lf 3227973) (lf 14228717652))) (node (node (node (lf 42334217805837) (lf 918844288031883328) (lf 42334217805837) (lf 42334217805837)) (lf 4228243487) (lf 16040943787) (lf 14362632278)) (node (node (lf 819742003734659206) (lf 1130511268005314572) (lf 819742003734659206) (lf 819742003734659206)) (lf 127556839309448) (lf 16577880275) (lf 7527046286976412385308)) (node (node (lf 1417261) (lf 1130534360165761072) (lf 1417261) (lf 1417261)) (lf 778333) (lf 8657969217) (lf 7527082316872943042590)) (node (node (lf 64324987412517) (lf 1062940781457539110) (lf 64324987412517) (lf 64324987412517)) (lf 1892547) (lf 3228009) (lf 8264925065921484406828)))) (node (node (node (node (lf 1204359) (lf 8855247898978539700270) (lf 1204359) (lf 1204359)) (node (lf 106115288719541) (lf 1153051257046302828) (lf 106115288719541) (lf 106115288719541)) (lf 15638241445) (lf 3473789)) (node (node (lf 1171595) (lf 1080976074177642572) (lf 1171595) (lf 1171595)) (lf 869299194305118384) (lf 1067481769849749676) (lf 1080959579020197934)) (node (node (lf 855771350710796430) (lf 138000521658416) (lf 855771350710796430) (lf 855771350710796430)) (lf 1062970472097415308) (lf 17114783975) (lf 7896071240443822080028)) (node (node (lf 8707709974640019669132) (lf 108862053679174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 794717) (lf 3359007) (lf 8265096195010743402526))) (node (node (node (lf 13221601413) (lf 8265060175009817395246) (lf 13221601413) (lf 13221601413)) (node (lf 1466539) (lf 8781695110963702595632) (lf 1466539) (lf 1466539)) (lf 16040927463) (lf 810737553593761820)) (node (node (lf 96766553849992) (lf 9371954913417183887446) (lf 96766553849992) (lf 96766553849992)) (lf 11953940565910645915652) (lf 1974385) (lf 1080981569252753494)) (node (node (lf 1351843) (lf 1130500274499485732) (lf 1351843) (lf 1351843)) (lf 16309199059) (lf 135256306679992) (lf 8855446047466539712540)) (node (node (lf 8781442908838841073806) (lf 138005219033168) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8523603999) (lf 3408183) (lf 13423247412))) (node (node (node (lf 13355901063) (lf 8265105214304626065460) (lf 13355901063) (lf 13355901063)) (lf 12953559213) (lf 16175145191) (lf 1144003926154002462)) (node (node (lf 810733704834072708) (lf 138004682309742) (lf 810733704834072708) (lf 810733704834072708)) (lf 15503909063) (lf 132507192107185) (lf 8855148809891132719132)) (node (node (lf 127005875364007) (lf 1062940781927301158) (lf 127005875364007) (lf 127005875364007)) (lf 135804116164807) (lf 9445881521099734106334) (lf 7895981169550786134046)) (node (node (lf 132504104607917) (lf 101165003030542) (lf 132504104607917) (lf 132504104607917)) (lf 140752589668572) (lf 3293511) (lf 123158993305676))) (node (node (node (lf 13758472331) (lf 1080973874617516096) (lf 13758472331) (lf 13758472331)) (lf 12953575599) (lf 7584194637) (lf 16107044899)) (node (node (lf 963870386419851398) (lf 137998105182220) (lf 963870386419851398) (lf 963870386419851398)) (lf 13758980235) (lf 2007157) (lf 900815593455075356)) (node (node (lf 59926672416781) (lf 16845832272) (lf 59926672416781) (lf 59926672416781)) (lf 1810643) (lf 17249067201) (lf 7822239229252087496734)) (node (node (lf 134702591025301) (lf 96766956011568) (lf 134702591025301) (lf 134702591025301)) (lf 1925283) (lf 3309933) (lf 7896071249239915102252)))) (node (node (node (node (lf 1335443) (lf 7822239238048180518958) (lf 1335443) (lf 1335443)) (node (lf 105565532897460) (lf 891802891542118436) (lf 105565532897460) (lf 105565532897460)) (lf 16443547845) (lf 3383707)) (node (node (lf 11745353871) (lf 1144037464077221984) (lf 11745353871) (lf 11745353871)) (lf 1153027620231119024) (lf 13503521126143666995246) (lf 1144013272338382900)) (node (node (lf 253981) (lf 10403086416) (lf 253981) (lf 253981)) (lf 16040648847) (lf 16577781943) (lf 918844285615964188)) (node (node (lf 61026184060967) (lf 1062958374113345606) (lf 61026184060967) (lf 61026184060967)) (lf 761885) (lf 3227941) (lf 9371954882630858309662))) (node (node (node (lf 1105927) (lf 8855392014166615818286) (lf 1105927) (lf 1105927)) (node (lf 2056363) (lf 1153052358839631982) (lf 2056363) (lf 2056363)) (lf 16577847527) (lf 1144003926019784732)) (node (node (lf 10134659219) (lf 85221681725454) (lf 10134659219) (lf 10134659219)) (lf 125908377247941) (lf 62129856913489) (lf 1144046257687216240)) (node (node (lf 1351717) (lf 90170356006948) (lf 1351717) (lf 1351717)) (lf 16309182611) (lf 8658002029) (lf 13423067166)) (node (node (lf 1450033) (lf 1130534363923857512) (lf 1450033) (lf 1450033)) (lf 1827031) (lf 3522875) (lf 123157516910646))) (node (node (node (lf 109960357789828) (lf 1008916279908368438) (lf 109960357789828) (lf 109960357789828)) (lf 12684992669) (lf 15638241481) (lf 12080930868)) (node (node (lf 954862087519248516) (lf 85222084411404) (lf 954862087519248516) (lf 954862087519248516)) (lf 110514274869385) (lf 141303419347177) (lf 100066027552796)) (node (node (lf 1400875) (lf 101166882185264) (lf 1400875) (lf 1400875)) (lf 1108007568553951382) (lf 9408965512754617893054) (lf 7084333437505344225310)) (node (node (lf 1466419) (lf 1098959682469265422) (lf 1466419) (lf 1466419)) (lf 106994141370981130044981282) (lf 3244369) (lf 131955623329876))) (node (node (node (lf 11611119757) (lf 9371864829330008408128) (lf 11611119757) (lf 11611119757)) (lf 12819292319) (lf 110016382146554406048989228) (lf 783720904101576748)) (node (node (lf 1302683) (lf 1130533258238197772) (lf 1302683) (lf 1302683)) (lf 44535388872717) (lf 16443662549) (lf 8264925057125391384604)) (node (node (lf 90673421238059478307651596) (lf 1130512371275055172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1827027) (lf 17248952513) (lf 7822284265248361283614)) (node (node (lf 9002857885867424759956) (lf 1107982275289464880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876069) (lf 3457393) (lf 963880282963492908)))) (node (node (node (node (lf 2483134469) (lf 7527136368864564609070) (lf 2483134469) (lf 2483134469)) (node (lf 1548467) (lf 1107975676206120996) (lf 1548467) (lf 1548467)) (lf 7449944167) (lf 3506559)) (node (node (lf 10671480967) (lf 9371900864724097204300) (lf 10671480967) (lf 10671480967)) (lf 1614019) (lf 16175194287) (lf 918839888039215168)) (node (node (lf 794655) (lf 138005085061236) (lf 794655) (lf 794655)) (lf 130856783528078) (lf 17249001705) (lf 7822338307344378200092)) (node (node (lf 131403519221927) (lf 1153030366660919366) (lf 131403519221927) (lf 131403519221927)) (lf 14832804045) (lf 3227943) (lf 116559775957036))) (node (node (node (lf 9597689991) (lf 9371954891426951331886) (lf 9597689991) (lf 9597689991)) (node (lf 4362575917) (lf 8781713156148537688168) (lf 4362575917) (lf 4362575917)) (lf 16577781927) (lf 783715955963707422)) (node (node (lf 14161207443) (lf 138000521560112) (lf 14161207443) (lf 14161207443)) (lf 8412670172895966150788) (lf 62129722695729) (lf 6641539521041959993372)) (node (node (lf 125906229502117) (lf 1153011673150554139) (lf 125906229502117) (lf 125906229502117)) (lf 117112149942421) (lf 1711438234393477180) (lf 123155906297886)) (node (node (lf 62126769446957) (lf 1130534364192292972) (lf 62126769446957) (lf 62126769446957)) (lf 1826975) (lf 3522881) (lf 123158187999296))) (node (node (node (lf 13624254603) (lf 8265096208204882935862) (lf 13624254603) (lf 13624254603)) (lf 4362592287) (lf 16040960235) (lf 1638595)) (node (node (lf 100615985488007) (lf 747682759690207244) (lf 100615985488007) (lf 100615985488007)) (lf 110514207752328) (lf 1153054011731804336) (lf 123155772080156)) (node (node (lf 15772000427) (lf 138000521101360) (lf 15772000427) (lf 15772000427)) (lf 712789) (lf 8658083905) (lf 8264925058224903012382)) (node (node (lf 16308936883) (lf 792724803814817830) (lf 16308936883) (lf 16308936883)) (lf 1876163) (lf 3162467) (lf 139653010145376))) (node (node (node (lf 112710479093893) (lf 9371900858127027437632) (lf 112710479093893) (lf 112710479093893)) (lf 17114325151) (lf 132507057823949) (lf 918841537910636588)) (node (node (lf 10478164998020038606860) (lf 85222218645518) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 130306960629957) (lf 16443547829) (lf 900818891990007836)) (node (node (lf 97318390243469) (lf 1130531062973005892) (lf 97318390243469) (lf 97318390243469)) (lf 1728715) (lf 3187075) (lf 9371810767442782191646)) (node (node (lf 101717107859607) (lf 90170020462628) (lf 101717107859607) (lf 101717107859607)) (lf 7047258149) (lf 3309943) (lf 8855355984270085161004))))))
set_option maxRecDepth 524288 in
private def p16927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a00ec01d068200044e38443053906460008a17022a00f4508803b13b2271c4ff804101322b7c07581ff13f1000600089ff143e284a0a5c5890b85000600e89c706820b5c50a83fd1422109455489dd0bca18142e28a1303de00040c8814a8683271c4ff8041085107be4ff80b7138e009400e83fd053607ba0a5c425025a0d040a54191858e07e44e389ff008203b405b89dc8317062c11081908b970dc418f42af826217fa0f7c2af080e0cec0f78a1c8b7312c422243f7813602c208ac11513b90a7601482dc822b271c4ff801d126e009405b811507ee0fec1fc83fd143a286c50a8343053e034415f8a830602294208ac9ff016e271c020801d142e0a7408a45a186da16761b8831a853b108c14e8a8b15c5045650889dd1426271c0218b0f003a110c16e829f004a24dc08a89fe858b16e42d0429d825a0a742ce85cb02960b140fc834b01d9045609881ff016e2a2453c815100360eec045827b022929ae175830a887f2b04223434195821122102c131040a10fa19fc341067d288621182c2943f04c40ff8a6a8bb310942ec405f80be0e2250cc3fd083e12e4223460388be121a1a8c35116090c5618a83888bd718142f5432185d60e2218ec31d06f20c822c4c6030b11185e0b7840305f62c1a2ffc09b02a516ce30b85b30435007600e89c7008227fa2ecc12d15f91736205845f0996122a283c03d15f62bfa00ec9c71432007416c842980ae00944ee4365826229aa00ec9c71432285c509852b0a4614a45108a1f143a10a41a684e313fe2a64508803d15f217342e785cb0c0a176c30185c50bfe1764283801d00ae0b6c50a833d0aba0d9200ec01d0052101c50a4afb95f61682588c24f030d2c3e0128056857b0a7c15e4b0d8742040a585c22103552c26175831e960f117423b4b05869e0e222f0c50907e90f5e30285e107ad055609881549607058c11d4b01862e02ca57fc12d085a052a54cc43515312bf60ca814895f716e42e88acc95f30a74214834d05892bde13f8af58782044a0f7c1ef01a92af61f584ac880f0a6c203833d055d0d6e15082d715790d661ac837706b5167e1968356841b010402b420b8416089c106458b8b3e17f42c54af3801200140734af1876e0b1c1a94aef87322bb61d883cc94d7014453543cf87660f3a575c3bd093a153a539c27d14e503be2b4855f0fbd03ae077800f01d52a5e2898a9695d30bac18d4ae7816e033a248c57507a112361cc83cc87b712441ed848c95cb05dc30785a58bf21692571c42308910cfe19f838895c3088c10e83b50229027604e801a95bf02dc0744ad787b20f6c25645a98af20f420cec5a90339168e56b85a28c1b104c30641398256007c0b8813895bb02dc06a4a2b876e0e22513ca29145612c45134abb84362aec3034ad78c161862062c0c515ad2b6e1cd8aaa916309bc4584ad986da0dc418c43d3853e0e641cd82be87a30f4c1b683d08b8318842dbc21b0b8216da300c1fd0c3616c630085b095af0e840824a7584f629d2083c0f5020d15362a6826f09592b561da83cc95a70cbc2764ad18266057400d4acf84de0a3a2bfc57f0b960b0a566c42d05870a7416141a18342153425645fb86fa0c6a2f9c29d007a0b122ccc5990be617ea565c1db04752b26098843b07e92b1e1d9831a958b10ec02181529587179c2d5c5fd0b552b0652685e28bab2ad42ea4abf807e0c6a55ec0290579139e1fa853309ce0e2255dc6170b652ae612e8286956f090429d42ad85360ab255ac6030b952ace1ba8387060d2ac609581388d8b1c2408e86c4955f0124028831a955b0a6c1fe82ac95570ecc1e64aa987fa1122553c0b701a12a961e0827f0aa92a8e1cf82b1060d2a8612484750a7d044e07b81129163056c0e281b0910f09cc2aa40d781ae22242ad888681af159c2af88b081a7034c00480d6853304bc013841903da051214bc299043a0a5a54fc1c514bd00de01b8a9d8262054a54cc13115312a6e098844102a52a660ff8154952f09e42a84a95826210d40a94a93873e0c2a548c5010a5d2a3e0ed8206951b00cc06a4a8b8c06178a544c0b701d9155e2988556950f0a7c097803500352a1619683889507104c17f82be95030e7c1c445f18c0617c253fc41b006a0aea2e4c5db0b911656302859480c703ec03142e382620b8a53ec2eb060d0b8e0aa843508820b8a21fc43f02a929ee05e80e694f302dc07340cb8196031400d4a77873e0d1a53ac3bf01ee028408a4a6581ea2992539c531077a12ac2aa4a7184a20a52537c5c70b0f17f42c34a6381ea298a2f6c5fd0bd929b630285c494d711040aa4a698bda17f42e34a678c16168a532c3a314c70944083458d874616322a8c5310aa118562e286050bc9183622f84888beb17d426445ad8b5a180430645f782b606b22fac6150c2e17d22c0c5810bed29561238a5494c3291c3034a5f849e0a3a10cc21903f9297609981350475296e0ad818c94b3294c1434a5788e205da52ac39708e214fa529c5dd0b792946083810304aa0352527c3970a792936301859c8b7f188414385858b0a16fa2efc57f0bbe0f5a2d4c5490c3a17e42d445a78c2e169a525c0b70035292607b81148c130cb41a445dd8c1618222c7c6170b1d16462ee8590948f185c30a4a45849a0a3a2c6c0f50102095c08345838b061632082c0f50209) (ReplayFast.packedGroup 6 0xef415f4b41847e06e45a04323876e0b4419141b38a220ee415f41af836608a40d74b4b8ad6144427645738db61cdc2b981190f752d060ac81768dcb019405645738ae61cdc36d8b650e121b9411f825f09221c6c238856716962d0429f4b4b89222d2c38d410380f2040a5b9c55f112d2dc613781ac96df06ec0ac847300ce05da1b2c36506392db624a8b6b84d60ebc2a44b6984de07241474abd882a050a1f2c3e515792d9e1ca853e96cb0e74555457b837615ea5b1c4e901711b6e39b86db0af2047c3e546db8db61cdc08f8b5b0f952d8610a829286830ef41a046db8e6e045c36d4b5f84a218125aec5770c092d6e1ce83ce96b3074c2ed4b578ade29ca532c07914c92d560ac81bb02ed2a861ca8aa0966f0bac182448185e62cda23dc48108f60fd22b9c5730e6d2d4e139824f039a2d12449c57711252d4612284f30a792d3e1cd83cc967f01cc59f4b4d82b6071c04d84ab04fa06c25a5c607148e0f442b6871d075e152424984950dde026c2ff4b49892a15225a0c38b15552cfe036801a966f023c0314b2f88260af2592c1210f9522c62378897850e294c29f45f584ae17d20f4c24503d214f244ac2571129030619880c0829b053404981aa912b0e7459646ff882a0512362c24f038a2cda30fc32d06a917d603b81008b23156c2a4457b892a17d22b9c11d022e047c59f86c50ae615ec38c8077039a15dc14a8229039a16422bdc1cd0af60a54114859100ee1b6a2c8c0b1016a061c01f8b2e8ae715cc2c686da8ae715cc38b8b25111915ce2b985910c3e2c9438d461f875e09ac30f8b2d0db5187e0e6838b073a156c237861f0a9218642ee853f048a1bfc2bc8893842a0a5a30fc493092a1bbc04d88b08b231c6444a8b2d00ee0db41b8838b07420404449855b08de225c44a855b075e09ac0e6828f085208a4414818d030e125401884150a92121c30f845f0b22043404280ab00ae011419148978426085442b884703b2091427981e90a7d1b163628b41073a21b22b9c1cd0ae6225c5a3c273168b15bc14a4b43809e29e22b9c1cd0ae61c74592c077164917d62fa854896832cfc59686c4967f093c12b86c58d8a048c08b87728c0b09b410982928b5b09ec30241e98b5a07a259ec229031115ce139857305292cee06681049673072459bc26f05292cd613781b0966714142a3437786ee0d12302c0970c092cc65308546965f009c02b4b2d80ee041a595c1871653057c2434a4584da083c5224b2780620502592c39d14c52c8e1ce81069643103c0138142926b0b6449a4a4b808e292a05cc0b903c52ab60248aac955310945544b1f884a112258cc03116312ac6018841903e205121ffc3ff15612c7620d803505492c6e23381648b2b0ffc20f84b90b2a2ac218ac1ed02890c4e18983149633103c58bc1eb02892c560ed820886130bdc184879c9563007c0b58ab09627064c561c1c115860f52586c36d06ad2c161298a5a9533103c0a145958b2a2a62515c32d14552bfe1cf8a6a95fb0ddc1e64afb8292111a57cc41b02892bae127828f15c708a40c64ad38836050a566c17f02852b1617b87c48b5f0954187c3a30209052e212814a83fb16bc0fe430986120dc41874ac1885a00f40cb82c4855f11041574aad835217e24ecc9d9110d021e02c82f7010d2a961368290953f076c0f9416382c60fd254cc5e508892a2e1be838706352a0e205860286870d0c1524a7f87c6121a537c46700ba059249bc149126d295e1388294865724dc2f385b5078a0caa528c40300b200840b7806914de0ab2527c3991555112e2258328938f088408345d987f212f422243278b8e16d41e283268297176426289c68293178c55a8468810f021c0a58148943b031c06048878042221a50dc277021d285e0ee80c0942b04c400d4a13873e0d1c1bf8306889b0de41e6444b8b6a171a1eac44d07aa112a508c3b5022127fe2098a6a926b01142e74933926624d41c449f9877e04424eec4cb08b5276630a8936938f2b0449b45d98072176249bc3fd088d175621c82048b17108c26282c30baa0caa044c12d0b160222443c2f715590b1616284688ba702dc2e9461786ee0dfc18d460b80d6006a302c3b5149117462b683d0807700ec234842d032a0b162e882c5025917fe55583b30b9517f60cf85f988762a722edc577052d175e1df827f1491174e07480ed04ee0efc52445cf886608122cecaab07661672155c24914ad068625a8616827713540d0412b825604ea07fc0f101fd0aa614d82a882930a6c155410d81e60432096c12d0291051e09681468b8b176c2e745c38bf2174a10dc60b043516d62fe85d6843716d410d458987d612222aac0f51619154e1ce8ad48a9f04c456244058a662b4a09cc405027113b62988aea88d300f4566442984de2a7a1a0c531110d030607c80c0867314cc276416582660592169c5310a9d0afe2988552857714c42aa410181ea0402081c0f50205042607a8108828b04bc0a24143825e050a152c29f057d0a7629a8468840b0a8416941e3826a078a0ffc2a5067105060978140822303dc088410f81ee043a0f7c24b149d064614f82ba82a7013410241518a622a9208ac29f14fd03761178229040d007600d83e702a500060008a17022a00f45088131007627644e389ff0082064400e808f0136054c0a883e701ba)) (q (ReplayFast.packedGroup 6 0x10b41624185805a0612100c035007500fe01f8200830b10540c281428403028c05380008313029c18d405187c6122201dc181157900764d2838706fa0c9c18d88cb003a23d401d802f053e0c9c483823501f208ac07d8051008a253c00d818912c606ac1004189803a23d405488ca80a303e407d813100a2006a01dc03b06ea0e1c182801d11ea232c11a822301ea03ec01180a90312020a193c01d064e23d201dc01d11ea00ec193c0a3119500ee00e88f501f600b41c380f9007604bc00d82a10bf500ee00e88f5005a0c9c20d892900762b344b14327803a23d4016838701ea0dd407d8305010605fc4b189290077165c4cb8327129e011c01d89068b2f013c4944327870e0df4557801d11ea00b4097838701f20df407d801b05420c6c00e88f501f600b41c380f9025e006c150837d155a0c6200ec8cb064e241c032801c864f0c9c2cb4595804e063a193c38706ea019418588cb06fa021418d859513020bdc16c89b1064e221a2cbc38706ea019418588cb06fa021418d8595158a26022cac045005219e416b83e103210c5618a814503d60d2200ec03f014e0072266c3f9088d122e07a80f708431efc36f81190e7d0ffe1cb824b0a7d0f260288a9a855f00041578095116d0e0e205842f13b90abe04280aa8403065432a40018002080455680b0850b006c150831a8403000411a822b055e10820e1c2a10631000611a822b050a00040d680f501ee1ccc08b86d4800302c400e8201016a000431d8223046a061c1e4848b03850a1605883c9044608d431d8187000202d4100801d0706122c10080b5000218ec1118235030e0a141c38375099a065c495816b0ca60c1c1ff8940899b0e1c1ba893d02d6194c183898507ff0bdc3ce438383860a141c1892b032e24f21c1c16b0ca60e0c4a5859512a50e0e0cb8985136a131421289d8850b237c0cb88f883870e1c1be837507060c5c4748933132605ac1ff84c50b2e166c2d585c90386221c1428975133e19e426686808ca700a4329467981f203ec14f802900350f261e480b501ee19e402a85728cf303e407d801b0bdf03d407b858b8c4e045c31c448b803a117c11182350c76061c20585ee87bf0fbc24743c9844608d431d8187040200741c38375053e0f7c1f68307091612bc1e488e511be10b456088f90b9a24dc47843c9844608d431d8187003a0e1c1ba829f060e000410083ed07be122c14f82c1070e0df418c85cd099a19e44a0897d131600f41e4858a8cf30bdc331463b81f603e409780b5004e006c07a80f70c51000605a80f901ea03ec07b8001025e009c00d86298c52045c31d400191da02d410082350446061c000816b0cf2194e07c80fb0ca2194c00d4679804a245a325c40b08be17be2658488855f2a6c15781b08a87132c2434449881629fc22d4421870e0df418c430d80662b9a100c95701f203dc49280e901ce08041c180f715e215ca184c42108910a9e32581190d4104e62a1889080d30f8c247401d803a01a409c8959005222f209cc06911c2258c00e813902e224b401388bc82730dd41c382a7061a01a44708963044608d40c6813880d317bc00e88cb004e088c11a818d00d2260447a88d506122692034c0291195016602c80688bdf088c11a818d003a02d42f78029004a24441ba838700520c340b781388bdf22cc01288d68b270bec528457f8bde1724156413985f61e7200ec223046a06342bf8139044608d40c680f9045603ec2c988db11aa19fc00e81ad0262006c14f897911ea2e2449c401d91aa19fc07c80fb0cf2240449889bd032e253c098801c926319e433f838701f20df407d82f913520c640cb82a1142a251a480c67901f203ec47a88f9032e237c098801b053e25e246ac8d5170e23d246dc38706ea0c2a46ac16b02de24e22c9c223046a06341c3837512c6238418588d48273088c11a818d070e03e41ba80fb0272258c4708593125a05c446a8b8f06192356496817101f203ec33f82fb171e25622c9c223046a06342bf4139844608d40c6857f0456088c11a818d126204e40d58b85070e03e41ba80fb11aa05bc2c9867900360a7c186867f05f625040ca890091ab237c46a88db032a05b433c4593970a05bc1118235031a19422bfc0f901f62e2a09ccb85044608d40c68931070e0dd4185831701f203ec5c6816f0cfe25e417c8a87128e263c000842d007a04e42bf8592971b03e407d8b8d11b605b433f8979171f0a7c328801a971b03e407d812f150e006c4bc86629717050c09783df003519fe07c80fb0cfa19fc00d497992f20be417a88e492f323b417d8978970b088c11a818d01f203ec47a8b85003604bc49c816b0ca12e161118235031a23d41c38375053e0c344c08b85127205ac33f82f7134924c607c80fb0262006c1ef893111ea2e240a18938971305ac329493186ea0e1c14f830d12620dd41c3829f061a05b433f8b8911ca0bd44764b89853e0bec17c897892630f7c14f8b8902de19fc17d814312612e260a188da8cf303e407d86790cee006a5c3c16d11b52e161ef8142970711e423f83f4970314d4232838896ff04cc09881aa96fb036c070801a96f705840d84b7984ee0eec0718112874b0e941d38884964b09dc06f810e8f7701fc0844737874e0ea43bf46db8376125451845738db61cdc2b98b250f752dde289827916eb) (ReplayFast.packedGroup 6 0xdc41a24acf873e0d12021c0431539034600780d0959b09b4109828e92f307644bc4ac5837e0a1a46bc45305b917060ac85c10bdd0436135810c866f0e3c46b41e183c20cda55ec0990165189608f81250c492abe09286d09537047c09286b89533098412e825b10392a5e1df80991611191e08f8646951304943604a87849214f2528c21d0411286e50d8a50950b0dec1c2831e94ef0edc1aa444188820fd214ec3f502be0a72534c53f0bba098452bc5bd050d294e113821d03e928761bd8385063119fe1268ace880b095433f41dd866207720efc1df0809169e07b85a68cbb04a432e4879882a123a27dc36306c221e203ac075003507760ee8a1c87bf0f841ef406987b201a2202c4fb08091cce129873294a3191408d86309437048409386228aaf08742ab4a0f823e04a409286c29417107c22348d585ba104c24746d594ba235411d434380f20d0a006c00d0da913f61d085c889ef13dc27e49dd85d601ec549493796aa168c2f7459184ee10fa12fc26104be1e5a261c0990bad0afe2c882730fba24dc4ee8a6514e207341ed880504e609441498387077a0afc0d9852301d6283450784c3141524de5bb85918b221eca263c4c70c3916463ef89dd04a2286c52887dd13ba09441c38b39126e1cfc3db87a10f5203cc2c84a5196be277250dc077039a04045388229030e1bfe0c680310dfd16461d7849503b2035430c8590937b26f436f4a15822e1d424ffc213052d277636f8387137b045c39f49b58bde298428b4387877e09c41c3491794c214fa274c3a1020d02f605e823a840709fc48b81b301d902f610180bc83c7078c11d40bd817a13a40f149b181e203cc36645bf8b7e143a4d4ca531571020612b808089f3099427c49a58776167a148c26d0521267e120853e91b70e8451544e7887a139a06ac1590486086a009c25114ad001e003801301a9228e2ee853b02eb299c10d81e702e92016402846f11b520164518804932f061c22f8993882a121a275c4eb066a078a2e5c36d0b950cde19b8338814309ec0508b7e83d313cc1c981e889f30eac27c498f848a145a1ebc4f107ad0a46109829093170f64256498584b6098443243ad875a22ba4c0c43307e924de49b881904ca20fa4bec56f057d09e613c85130ade2dd20d3c56b122d01860d3806092f3099428286010a1d25d60c3841512ad258e207814492b313dc2024957804e0512024c4350091254e01a8af889fb13f41fa44a7847e05d2251c4a3094d034600280d0914711d44514901858e0edc480436586ca06ba4a7c2b114ed252e350855f0d69131e2c084c68a970bc451544f98a0a152a0a7c1db09fe13e40a749478a6a2c0a4a0c32d073e0ac41a240df81be036400d493d873e2a12030c06116351eee1d182550f75033628083a1019907ce0f9841903ed194e02780ec8b4f076c329415783ea08ec09b815702e903360668608833709a42d3819a926709cc4994939873e0c1249bc26304d22192133c26704d21e5a1a3c38106e60d1a499c571057524c62f685e6925b10ec25648df8666142c27c88de853b11ec14e83f4836b12ac0da492b8226011c524407d84a6032403e81009253181c523850e924b0b1c1db8318924708bc0c348f987ca23e20d5c1b1035610ec0aac04302a9245e289837c92230eac2f7467f874219fa04fc49d013d241e1d18a6a9203185c1aa45998ace1ac227ac59909e923fe0ee80b703e523e621b851a8577127415d48f5877a2c22478c2c7063923b609a88d491d314d40af823a83f7094c09f84ff03e9066e0fd819a821311c40ac817481030204084409f8ad62a5a04ec09f01390aee1de82ba8f7703243dd48e594d211da470c0c30192006a11ac04d1539058e1178221046a058a46fc1df06711ace01881428d631ac435983f491b711c43fe48d7872a0e5c391429d85e20a7246ac1dd0035232e22c84d882130e8c084416394ba058c11d48c784be096c3b848bd805a2a6245bc25d116d01260248154917315ac19f48b784b62062459c29f05420b72399c23b14ba057c1fa41c38546070a36ac01301d919fe06681088cf307ac0c544a7894e0fd22cdc3a10b35194e13b823a8c7700b4566441784aa105a28bc46f16cd14362dc8143004e0b9a0a7c3f50a1a053c103450d8a1a145c1fa44998932126c1fa45fb84aa04122bdc2690af5133621284cc8bdf09a45a4448b85d6122a142c41f05090c261fd83088b2f0ebc2cb450f84ca143a1b5c3b306d50b4e1de82d28bc30e4c5a845c984ae2cb220bc3a116750abe20b82ae8b7300d4569459b820a041c02d80ca8b2f09ac2a3450f87562cca1a7c43d069e0812245c9ff060d0f2e2b5815081c7038c50d436b87360f2a0fdca470a9215141b581fb0b6510fe1df8387813229221bec3c104fe0afa19fc49d02a10b4e252850f05a500ce019833f165d0d0e1d18106864f143c2f042af80660d0a142c3f90b7104b61cf82eb145500fe0208a88805f10fc0964001800202cc000802f008e22e2017c001055e0df41ba80f7118e0f341e2802f0ae60b9c111822b064e122a017c0f901f60a7c017866b0035000601f859700020e1c07c837d01f617bc1424597846a08ac0298043008206ac3d189251246065447f4001800a008c00042c5807a0b121f1c0a30635012e02580ae864f0a54295828e858b))) (q (q (ReplayFast.packedGroup 6 0x240a142c96d143e249a0e0c00305ea000c182837b06e60f341e287ce83630f2424f889c828f0a6c200414380060c1446182f505ce1f1209fc003027e2324461841f028622fc0a388b50536221a0a3c493014a2a120a1c003027e230c17a84b3092611ac18281b709b61f4209fc0030966124c2358305028e04fc0db84db0286067e17a87d0828706dc1fc84b3092608dc1168143014606c448183c9005e250a0a1c1b708d608dc112818d11ce0be40b787fe827f051c20f80030966117418281430832067c09f82850bc6179c2f885b50382240c05288e705f20ca20e0c497032606641e48942827f000c18281430832067c0a3841f0382000c09f8a6d110e02a447e413f827e100214dca6d0381067e259849308d60dcc1c0895b09b625a417a819e8287051c01380030966124c23582a1060a14d4299812f07ea050c14d817f12b6136c17a82c9111d0a6e013814302ce0fe4001829b11ce0be4142893108ed0a6e013814302ce107c1fc800305ea11dc2f581c18bca17620a3c027000612cc22e846b12fe100c17a814712c20a6c0a1863b02ce0704479429b883226e4001897f05ea12cc249846b060a0dcc1c08345067a227426c833d0aea07ce1e2889a828f25fc249830506e60e040db84db028e10644dc819f868a0cf444e4147860a223c0db8493045a04bc220850d129a17dc0cb8830827f29b45ba402d8326065c1e488ba800700c429a8237070a14cc11c837b045a0dcc298812f060a26444bd82a11302268c0168003134e1054243803708f61104273895f083a10e44a481ad135e26ac0cb8a190f5a1e8c2f182cd149a1e9c2828146800700b44bd8031132226044d183fd05360a8429a838504720dec1b9812f08d607cc4d6800313561174258841f050a17942f18a6d03f223bc0bf84db0cde177c27184f1135e1ed409f84e6800700c44c88981134600b44bd83fd0a6a14c421c8003095e12fc256895f02fe067c47789490c2a07e2001c02d025e14cc29a803113220a8421c83f5027e26044d181f302ce25ec1fe83d50bca29b40fc88ef02fe257c001842512922c4c1e44003935a25ec53689a307fa0a6c1b98381068a101c19e800305521ec423683d683e72ac448c402d92f600c44c8898113460ff4182812f005a23bc15689a705f607e453685e503e626b420c84410f3a252423884cc83e713bc0f942ad8a6a21e2016c02d028610640c289a7060a07ce4d6897b06e60e041a2833d0f9a11d43cf41c191ca07e20d1c5350a8506061c2837b05c1051622c86a6807b14d44c9403b885e12b40d1831a806f14d420a8181091d00c601e897b12262ac4156897f08460fec01888e7030a260c25e84470bc6179c55a85ab0076256c4b68b1703d60f6459381670382064c2348a21006e250a01dc03d0062239c0c281f3130500c601e82ad12fe244c5588989006225ec18282c1028a256c01d898305f212f43e88537131a135450e414580ca00f44898031036e05140f5896c855b00f41828535025e103c1618983055a121a170caad06350b0e097840f05860b0429a85330cbe0fd4162c42f14390b0e207803d12f614d4299812f055a0b0c25984c1130e256c217892d058a250a161c4590ce6114a156c5350a66113c22c865f07e9054e5648a1c807b0dcc1c0803d15620d140a941f381520c14160863b02fe103c17087c508ea1e6a0a9c15303e600f2119c22506e607ac06980a9020d07ce18281f3134e2ac44d682c1067a1f1c3e682dd08de11643eb41f980420ab20f9c415162e25ba0a9c03d15620c14160853503e60bd417b8153081e07e424384cb143907e620785350a6604bc4e088f70c7625940fc83f5086a10bc4a88ac1137d07e619e866482a70bdc17a815303f208cc45a818512e508ce1bd822d161e2cb20fcc2c105b9054e55882c1162e07ac20a8153138107ce18286630f8a0b0429a8533025e0b742078452807b0c14160891903e61f141a3803d0f9a0b7c19e8299123d07ce17a82f7123a061446c403d85820894119812f068e00f420c840f03e6247c0a9c2dd0f5d00f616085350a660dec1c0803d06a624841a686690f92235c1fa403d83f200f4485842d02a624320fcc347058214d4299837b070207e41aa8153121a0b0c2bf891b0b8a17a455442c38a6a14cc21883f50cca147419e891e83f319a43e483f508620b7201ec5330a620d2c4858153121a00f416185070b8a07e42f4851b155210c448d48b388b222ca3e1c0ef0f851ebe3e384f30f5d2dd62f282848f871f0c2ae87be925b14d4298819f12592c5e0188b1696cf10fc2b9445388a60fd2182c38506e60c1c0c2830496bf17cc08a4145846e08940a08145082a06323d5c1970f552c7e013804500ad17ce1c28373040217cc185447788ba12c423b4981825e103c4c044418a6a14cc150844092cf131425b89668c2b185458f49818a6a14cc1508980858b14d429884ad03260b12156c2fb05591086507842096ab14541a94b518a6a14cc097829f08360fd2200c401067a0bd41544b49884610944a243fb87fa0fec4c4402f807206540174b3b84a20402599c42f09a2116a017c425005d2cb6089857292fb09cc4be4a8185d62a02587c041161d2c6e1d18b03943619aa2f9c17f0b7115fe21685f283430bec010857f03412be613f811289d309442744ad386fe) (ReplayFast.packedGroup 6 0x12240c18a7c80b7185c578402b80b600ac00a42cd94920b2610e8106858b0b142b485650f810b163ee85670f7d0ace22f8439040501fe159807f060d005600a8a4a85870054399429d802a0a72160c01511d90ab600a86d48553005447042a3802a13da06fc01501bd053e00a814e85430054251429f802a126204ec0150139058e00a8162853700542cd4299802a0c9a149c01516f90a1600a8b82819700540654279802a2cfa119c01515a1080e00a83f48037005400d42018052011416b820506b604b40c8417194c2165a0b5c00302d624bc471817112c907e621a815480b3016450a86e882df03542de416b800605ac0b7893a82d705b40b588f683e708b45b3416f82de2372019c30b006629f203ac01500de01d20f6c01500e2182a0f5c1eb0faa0d843e941eb86c60d7c3ec41e389f621ec1af888080b3047c09286ba807b0eec02c4015802a00f432e866c834709b40d141c3841e2a3a0e0c3a70bdd06c603b8186835f157455041a3841e2c520d0c2690b810626238857a8283026c0d7408788b2137a00ac65f053e0a8416f8015063a028c00a82a305420c641df8ad9007a19b45318624806f021c2434015802a00dc4598572812f09340a04059812e016200cc91716d500561f683e7002a12b40c481a114ea00f433682a1053e0b7400c825116d214ac59c41a194ea15ca0c4c3e707da00542568a750c510606128828e802b00f433684c3002a00660948646802b00642b7827304f214c41f683f1002a29cc31280f504a229c414981cd042a05940f1416784062be20a9c27f0365052e03b80b08293074c44941458cf22baa0a1c079080905061078aa482070e8c081413f848a29642f0413984e22d8208ac45909c100f624883b307da0f9c15082a3063600f404d85d10959021e2c6848880b309ec524403d8766070a01dc3b3071100de15082a3077e026418d4035849a0a52018c0990ae500be1718275152900b61248471071e14fa010c45f1316121a001c02112de0084001841b162e2462010c00316a2008421e803a8043008401780310886000c5488952804300bc016800308360dcc1c08299004100be001841b005a0d6c50e837b0006106c016835b07022d4421b8353163a17cc0188443005e16e401a8ab1162e14ba01ac915121e24744908483098a00da018c02d0006106c01882db006a2c5c48d4035805a000c01882db12e100c60168031000600d41c2837b157e015a018c00305ae2c7a016c003006200bc2dc816716a223344628201130210e445f88c912ce233c0168ac2806300bc001803104022332018c2c10a6a000c14f85330836054c0018b5100620b0416288c8806300c445f88bb1582233a018c00316a210dc4a988bb11a623040f688d102920c22017c00316a2107420d838506f604bc235802f006200f446484bd07f20164462831908762bec45d4059917e08dc1168441087222ec26d88cf035a1eaa01ec0030b7211ac11b8225005e063401e838506f60f8a01ec0030b720b5c03d81148063000c0188b50805f000c5a8803100062d7c1c2837b005e0624172403b886e2872017c0030be62c744a9841b053e14d41c2823906f60dcc097802f09ce2a4201bc34d0fb500c64c082c4805f000c20d803506e60e0418a4021962e0d22001c003060a00c40978021081e26044bb802f006e266417a8a1d0a6a14cc21783f5028a1aaa01bc031130225dc2078003060a14d42998531025e061401e81a311d6135c4cd82f7134205141fa843108a204e44ce402f806200844c0802f12ba000c18284af098200f44cc402f804200c44c088c51642059c4bb840f00060c1429a838506f614c409780370c762664475840305ea07e42e385ed005e12bc259803b133500be29a8533160e266c21784d30d560fd2010c003006200bc4bb88c5132a00844cc82f5097a0164475844b110d01660548003006225dc4ca80211332257402c88eb010e25140a580a31209021e0c08a1c80b312f41fe81a10b26021c4cd8aad12090086018897707fa000c1828185007a0ab447584af02ce008417b88870b8e29b42c385e500b224140438aad1416266a043cb4913b100be0018305005e04fc04388cd1186061401e8233116a12bc20f89d8810f000c01381c103e608cc04388f7014624240a181b112ca052c4a883c9032607ac0a08167158507ae48e81eb12e506c60e081f30466021c05488f68287000c26280a912c9021e0e081f3046604bc2998535054226fc21c83f50832270419e814307fa011400183050a62008417b888714da17940d884af098a12b44b28317032617f448489510072021a0d8c445084a06c44a842338542000c18285350a6604bc0c28415007a0fd4257841d0872276447d41f3854214d4299812f1306261c20a843907e907060018305025e12dc0e08983082a00dc156844112b6059c4a181971585070620f8003096e0caa0a1c37307020d1c5588344827f00bc1508003060a14d411b8533045a04bc4d9897f030a105401b88f308820fd44b082f7129a10e44db81ad032e1e92017c2a100060c1429a853306e60e04097813f028600bc4bf89b705ea10e41fa841913720d1419e837b06e60f340f9402f8382261c09785330a6a0a8421c83f50832000c1b98381068a0a144a1802f12b625b41198912805f12f41fc802f062e)) (q (ReplayFast.packedGroup 6 0x18e4090866a80730fbc1f483e1026204cc097810b013229d4261843f095a08742438039076201dc0c740399446276c5218039084e06640444311851a0a541f783e90622130c21f827b095a07a4093431185120a3609d8295036e0e1c0e481cd0ce2194432a8639049205640da86610a2e181c3078a470b4a2db4155867500ce0f9c31341b5870e0dac53283c882770a540da813a851701e448341b5836a0a540db83ef07c207240e6828d0516299433886510caa12241f8862708e209240ac8a6b07fe019457241b5852a0c440da83870392073414686710cc219441d886390caa092428b801d0c0e04d45238b6d0ce906d614a813b8806101c29881b502760fe20dac2950806101c0da81d4880f2d942be4403852a0a2404c865b04b2175c2be41b5813606d2200c4ad16110ff621f8b0286ef11d45728aa0852b074c0e881cb036e1954328865b04ba08fc14a85bb050d0a5620083bf039619540e8865102b2074c32d823f07fa06dc14a833f0cea100c32c819b09260c7c1bb8405825219aa201c59108010a5620083bf03a6196c0e5865503a219441fe84d51612198455084750c1e16945a0859100ca0a52200c4030c72074c200865a8807074c202865a87fb074c04c83fd0806101631c828902422d6c335440387fa026431c8401824215d433543fd83a6196a0dac131026609f40da43fb8ad2159435143f981ea095c52e43e387c6252a1fac5650aba1ada1f8c37306ea29721f6c49d11e90f9e07a8251026904e62bc813906190f8e2b4855d0d490cbe151832e859f0cb41db82cf16a90cbe1d080cb0c110b0626f845f09c104f609e82c0846f0a74590840f025e24d421982d908b6237c11b42c9865e2a02076c111021e0db416440098012001407643d78dc204943ef438586fe1ae4091873486ff045c08e86d8829f08440a7418386f2060a1bbc371079d01fe1d1807e8273093409c4109837604220e0c5610381070e13681c2821b0ebc08641638452058a14ec40f12ad00b62b2802c82eb090c0ba414f84ea053a11bc29f05390426124810882c708dc0b140fb825a2a2c07d80f905a201d400d82b915650d1e19682f4836709cc2b781b2802b2bd400a85d68657087421f41278cb6189c093866a826b04cc09a853104e608ea188c3ef07c2121a0d8c25703610c2e2ad8674854f1a8c2b283d10d410a2632d8627023218e20c1c37f06220d4a02dc2c700b504ee145821d026604bc09d818f00ee060c581827f0af9060e12c865a8277060c14483ef07d204ec116822b07c20c742e580ad04020b5a14ac9f90022005c056831d01da002c00882c700ad0a26145821d014a04cc097818f052a02641448626852b0fbc1f0858d090d0a3e2638b6a851303f41f783e1090e286c56d82a684b3174431381190c720fbc1f484910b5a12b40f4c0990bfd065e2818af082db12341cc837682d707640f4411b82b212540cd40e78236085414b80e702d609bc2bb86510caa06ec33840e782d609c4136811b042a2804008801701cd046e328816b04e619d40b5826f0caa05b40b582710c72046c32b416d82d609b432c411b823603cc122816b04b207640ac85b70c260a3c1c7855d150d046e08d811f051d046e08d828f071e05ac137826d04e609c412c8131025e18f4320864f0c8618fc12484f3074e15740ec81590c920a240cb86070a7e11ac14a85490c32035449f816d12d50a5624984dc832f291c2d9854912d6065c4aa42898c7e193c31e83ef07d20f8424484ad0c9a0a5424a84711375046e0b5826f04e609c41f783e907c215dc2a68489023618f4326864f0c7e06ec1a3411b82d615dc2ac828f071e09bc13983a905121a0c33d86770d0209142f786190bba14fc28b867d14ca046c195428987de0f842bb848907d205ac2a6828f04de09cc14486970d0a0c2c36d8694851309241d480f30aee1564277816b04de09b4139825909e60e14144868b0d321ab40ec81a0870b092434e86b70d220764016831582b22aea144c3ef07c215dc24483e902d61534137826d05121a6c1c286db0d0d0a261d480f302d60a242bb855904de09641f483e1052a1a3c0168607148e151c28785030d1a0cb4578845b0a5d0a560ec824904b208b4115815901aa06842d986190c0e143c18a812d0d5d0a3e186866a82d70d6c1128295051e084c1eb830d06b614c41f783e10ab215dc24486570cea194433586710cb209144bc816b074e047c238866700ca24dc31c803d0ca90a3e1ad8225051d0ec61d8868108de19f21ebc35b044a0f5610a828e8793189c31c811b0cd50ec623a84710d510e16238869a86b7000452e824d04a20d2a1a6c0a10ca90d2e186866b024a189a186c5a916ca002c00b80cf069a12441a586310c6a04742b386230b5a18b412e81bd027e293c186434b8246045c322816706960d6a0b3c56d02cd0d2e09181170c8a16b434486a307de0fa41f08541092a2aac256839b06950d6e35281230c6d0d3634981230c5d0d2e243869f08de27f20b3c011002e0ed40b34347892a11c4518432b88e218aa194c11916ca189a193c3b1169d0c563408aa10d510c360918632861711c434a4309808e013c2d04305876e0b1c57442fb813227e217cc1b915710056045801485ef2924495829a85eb0b1c53b42e386920c341a242e1894a128410142d7890e) (q (ReplayFast.packedGroup 6 0xcce2b38332833b0f940ce436b89820f0217bc0f511b505f607b817c84f309b413c42c98a660b2206bc36b01ad0b3612682f685470eec04c82fb07be0b3406d807105450e86092870880530eec1638459063600a4480437987860fca199c46f133d0ca606d80e102cd0be623983f081db04a4076423f847e0be214fc241053d03b61998a0f023e1d5c3ba80ed06f21cdc3bf8269065213f412c87490a062cc455043798a220964194c3630eed03b6199811f01da0ca2199c099087e0bec10e822901b6038419981250db10cce0b384810202049c01280ac840b0de428a805a81db047c2b28b4b0ef9017e1d083bb00be01c4166406b87760814076807100d60274093811081db0eec10280c901da049c04e833287e71c5426184208647025419140c984aa032408043f1837613221f7c3ef14a50cce524822906660b321f7c8df09fe02220cecad703390dde290837687d314d42a54379858e2a2c16383b711e20f7c30b837887cf0cb457843e388be10bc26584ac827b018c09e818e87c3047c3c540418082011430f43df858e16821eec3d914fd0f3656b8b328793289c1e08a39097228f21e0c4b5097e28ea1d8cb2b03150e262ae87428703148c270437b965e29f21bccb8109590d361b7834d16860d4a0c3c18d082a061a1bbc379076e2bc41bb81f304750de61c084eb04750dde275835306ae0b4453d436b8ad215742b2888a86d32bcc553404f865a0d4c027859e8577269428a82ba86b715ac0a9435186c61e02152c2e505be1034152434f808e29e21a6c36f16190d2e242847d01110ce617780ca866b0384093823300c50aee196813b05760adc567433386e2018a197c33306710ca62ae877e862715943cc4311839e224a186c1870316102c594430b94ea208a182c3dd0b11066e24a81590336181a157c2af05cd0c0e1c9839511310a6e130830282fb14c41e082c9053505e60bc817d047502ee05d8a8c84570ac411541758bba267c55b836902e90c0e12e883c860315dc00942ff84a22d1a17bc2730ade2d82179c25116890bc610a818085c311642e741c5838a085433f42d78aee0a4215ec50112810aee28a850b01110ace032846b14d50aa610985da854f0bac551429b856e0ae40cc829b161101fe1d180f505d60edc182807f0712023c04a8335003500ae196830505d6253c0158aa2845b0ac45698306802b09fc00a405f87760cb41d080f5022229241668127045a017a0cbc1970a8d0a8e1dd809d02220b340358126854309cc2b88294829707440a5429f954206e44d44205866a036c0618a1681db0274076410f812209dc1d0810f149203641bc8167040a0a62048c09116490a6e540833101390a66065855485270244149419184a209c40c8429583a629c2149c08b0196040a146c39b15a90a26163859c80530bcc16e82e50052049a142c39d079909ee23783fe84f309345654259859e0edc1d080f5065a0d4c57882d103e628ac17882f3001508ae22c82e6840b059c4e38062840708fc56241ff84ae041a0f6c27d038e17da0dac3870ae504ae27a812a8017002c19740fb801603ea00ac00b002900ae005802a833b002c159419980160b820c8c00b05ed059e00581ec80eb002c03a414f80160aa209dc00b0545037e00580de8273002c0a7413580160a82099c00b053d0276005809c8263002c14d412f80160a62093c00b0525039e00582848197002c06540a1801609e2044c00b0405006e005801a807309a40ce401780f202d2005c0170072196c00583290c71002e01c808901ce196c328823f002e002c12c830d04aa059c591867500ca157c05040e78ca2196c00581b90699028605083430caa19840ac8376811300e432d8017112a096201cc0170272002c0738133025e06c42c54017801600e404483c901ce01dc00b40398132002c202865b04e20d6c1bd8a48802f002c099812f1622039a008c2550685002e1f783e10072002c0088489039a09ea008c00b099e074c0e88127007215641f783e1091e0bfc1808011079e0f8a008c2eb0022005c1f98531077a0aec27683ed063208ac189835102620d3a005c12700720f8400581350276074c0c8819907c60af41f680a515fd064609d81d3026a049c01c83e1001606640c8413b826a00e42ac813b036a07fc126828c836b00e409a813b0ab206d20ccc55907c612744654135824e00e42ac83e100160f4c1e74127826a124409a81d3024e00e42ac83e900220f8c24e82bb067e2d2c26c821d08b2081456c831d014a041c1444135824e00e42ac829506d60a2c59b827b03320dd409a824d06950a5609380390ab209ec0ff824d061a0a3615f85650ce109ee2ac83d1027507fe01c81cd0762007409a830b0ce106661fa83ef07d20f841f986b50ab61ac209dc3ef07d20f841f983fb0b321a82093c12703a2073401c855907de0fa41f083f30332121c1fd839b0b320a9a093c13b07be0c0c0cc81d3024d06661f783e105ad049e03c80390ab20dac05283fd16060efc13d8b09099e049a09dc3ef07c20664053813b091d06660568099007215641f783e107be0dac53e848903a62c6a09dc3ef07c229f42e584cf091104c655181fe824f0fbc1f483bf0132130c2004039827600e41b5828d024e0224090c07907460efc04c82cc80730a3414a813b062200e45ad80898cb6) (ReplayFast.packedGroup 6 0xae418342b3823a1da20b9c4a7056605ca17cc2871572098441f417d82fa29f2179c3af075901fe1de809b05e500ce1db807901ea0bac03f803285e712ac58442a1848205d452b4299812a006a138c2610b7d08ce05285ca841f11bc3ee41cf872a225a0e1c1bd0f5105760ae848083831fc4033871083230bec04c83090b9617542d0416792522a820a5c24b07560f320a4c4950031043e1d783cc820b0e641a440df84aa17ec0618167020d0336035814a81930e54199407180e2130c000409d95ee02442eb80d902ce022e064809c80e3004c08f87388003004c0008071025221da038c0130002047c1c3878a8003004c000855d0252049408f807110e61dd4385859110a625e44218417021d01c61c3811f002601c42ae8001019a1e14045876d12f21d9c20b835f0f05022e128878905821d2c0168607148e0704082875a80e3037c03885590116004c2b48877023e073c3c540df8aba01c6094801300e221dc0458577039e004c1f040718116004c0008071082e037c0a4810f86be21c206fc14910e501c60098001023e037c08780710602210a038c97900e20c04429407185f20d7c0388870821f0004009811f01be1dd43b3825103a625e4566876c81bf21cc1808784811704a40098313024a15743934013802615a4009808b01be043c1e181318986035a087c38701bf022c0098565080103161288b3881830934302408b80261564045833f01160304150800106a103060458933141d022e0628191041e070c00940718122043c04581310532032c10f807102ce037c060420f802615640e7c27105290646009811f0711031600980c5070e04940c840c5818a004a0e1c3c30f85052e12b807703a2070c06481010b92030c1b6809d007d04560e783f4818b157408a40138252004a05bc20f153d004e00984c30002047c0a580b706c21de205bc00100260d8408f874f016e0a843c9847307b60d8c2b9878d018a15bc02989cc8297052c08f80130466004c00084fd09861de41af8776846704942a083788297004c0008233070e052a148c24f168d08ce13981cd05e507fe12781cd0ade0a420e1c07704ae01f40ff810101220dcc06182330b4d004e094801281d30944566404d8346070c02680e885f309445ae4219842610a2009c001002608641b0888484330e1c10c40138646004c000834d06ca0d441bb836106160c941e181c1092a18742c082f90fde13f40f143778f72220c4bc8845082e0d7c43e4365869a00042c8835186c2047c3bc434d823e0e1c1b080010e790b0612882c086470d840008323024a1c3a191c3870002052e1b080b6820b072456640b7824a047c36540138002047c009831306c202da01fc111007e02aa05bc3a5110a1de418582690b22026421f82fb043a052c3f78aa10c0e291c2a484930b960c7408280b70ca50c4e0008013024a0bf61b0870e85ef29d43764013823e00040e982f70aee004c1b0873c85ef074c08f8125000215dc449829704260bdc1c386d10d7e25e436042f7870e1b2a174c09500a602ba020c09505d100f60e982a88003047c0208001007a1ce20a9c55902a6035a000c04114ea0002174c0530165099612b8077038e296c24381c584ae056c03b8186835f056c0d84197893e072c04d8364800304a4000811f0e6906462ae8714828b008c02b4001808209bc0e4800114e20604290811f04b2026c02d8350818b094427480c502cd03b62498140800306cc07680010aba047c189400181da06cc02081c90786049408f86d10d9e0e9c237800107b601640d7860706c6291c2b986c9065a05143608265032d05161098a45139627ec503805515cd0006000826f049e056c0e286c508522b341bb4115824a047c36840ed8aee010436281c904de026c24f8b7b010702c405980230105010607681b300810336092811f0d8d010607680cd022a0104092811f0de21d6c03583bb16f2202c2ae8191102a05ac4154115819a03b4092811f0e4e1e2c035830107762de442583f9032221740b5889e808303b41c3855d019a049408f86c700821e240e086190bba1e24016874b09fa0d8c3c1404181da074c0668125023e1b1c12880410f06224c16b876702d61db2066c0ed022a03340a28841024a047c37d876300d60eec5bc8811032220742b2816b10710516076838701da0334092811f0d7a094408a8323064a0e34237814507b61d14016860f0eb20d8c2e1875d09d20314032816705fa014c17488cd05ed051608f80cd01da049435e8251022a0c8c2b081cd09fa2b343ae875502d605143a94323824a047c37c876107762de40c8806b0aba206c41b816b101d051603b8b3b0b920dc40e6807d042a05140618181004208a42408323003503360768387019a086608f8742819b15741d3811f07fa03b420183250382125430d861d0b62160417c836304321d341e680cd048a1d1a10cc26904a207342e4807709fa2b341b68b3b0ede0d341e685030431100e08a8401823e1d021fec0ed07e70e1c54d430183a60c0208ac0ed070e03b42bb81d311262a6c14a822907e604542b943fb826613721fcc565114d0fd614a822911260fca020c3b704a213a40628167012a010405943f384a201dc0d886ff16750fc612782c1839a2b3208ac2c708b2045416088d4879b156c4da43c189a20f32116c39f0459))))) (q (q (q (ReplayFast.packedGroup 6 0x626000882482eb00043974165800222aa0adc00110c505460008888827f00043cb413b80022292099c001107d04a60008806824b0004446411f8002211a081c001105103ee00087f881e300045b2885081cf056c4cb8a5a81970bd4578851906d102f62998535011102ee10e8ae280e3000436f406f80021eca027c0010f7d00ce000873e805b00043e5402b8abe09c200dc0010f6d004e23880bc800f0afc000c129024a004c1f980130786108417b80130786108400086fd078e01c400381330e1e2de4382816b02761c32003c01300021bf412280070e2a0e9c1e38071071e1c4c2f786190bba00b42f0853d0dc61c34277807b045a0e82009c25f002629d4038811f02060d0c1128079003603c43bc401b80e20d7401582a70ae5004e12f8175078a01c42c68013003600ac0cc85728057047c3bb401b80e20d0c112810307860cec07881e28027004c0038737078e047c3be875703121d22009c007023e1dfa005c02b01f208e400d80fa800f00cc00580070025002e00581510252002c003811f0ec900ce0a8800b8986002c0038a0e801704a4038806f006614441dc80f50a620cb449e835305da0bbc027800b019610e42ab830e806701c4073806f0a220ee403881e500660e8c03c80f5051602ec53e830f0c1a155a019c06f00e20e8c298803280df130c038807902ca0ef403780e7027d0596003811f03fa1de205dca7d017607ca003cb5716a60e1c2b7800104e614c41de834116ee25f42508a9b01ea0944003823b16c60c3c038400784a229bc0b284e9000e040212fca6500e104ee07b839f07d20b3c19682bb02760b8a121c38702f108c610f8a508457130c41341fd86ba1dda0ccc45900f208ac1588aa303fa011419c8a12826704cc0cc8071023e04a4092823114ca00443b2423180021afa0ccc151026704cc0738070826701c408f8129026629940ba87348267047c1e18133155e10844bc81d305522a22099c125078604cc01e86d712f20f5a099c12502520d7c099807082eb0484038412f87b628a2037c3bd00f60e7c4ee806f091611f400d812f161212940cc817504622562117c06d0531088612088b08293156c0a44179953626f2001c00302f104562bb811480df0e7c037420f84a22da20e2c3a905e506be0e381c482bb071c0d7408181022032036c06d02b904f6117813c82c3036c19a412b881204aa09fc2eb073e01bc00d813e82af2da4110809b166900e624a803881cf2d2c07340bd88de1fb2049c56b017900060f2800080c7018c049408d841e055a037c0f9066207ca016c02d0e25018e0b0808d05de01bc0314093864a02cc05a809300e908fe03082ac841f000c0fa41fd85620b720bec521070100060a88000811f053c08040019536004c1668a650001004e094811f078605f4009877480370e7c1758095011e01d415c801a83e714c41de832083df09cc01a413f827e0c7a0f3c5a5048d039e2b582eb07da12741de84ed05a6025418c850905c2039c26c41d987460a2c03c837a829311c41248148835b01ec0c5408182a206b408f8752806700cc04041ad82a201c4008811f024a1af20bec01108410546261838702a204a40008121024a1bf20a8c4c3025204941c3800100220bf400883630e1a0af438441338e1a04b607b83bf02662a5a015c12d03e600ac1a3413389360bac164813301ce0adc49c40bd81ee14c413f815106fa175c05e8af681ab076413180d503f9058e0b181ac82d309ac1d780f30a92006430c81690435027e3d9809f070e027c1078a65039a01640f7832303ce027c0e4820f14ca06dc0be8a550c0e291c11f873f16da1f7a11fc09f03921ea20bec47113621bdc366873104ce05641d7849502fa15220f7c09f03a61f720f3c09f03a60c1a0bec1730c3105d64ee82c90695027e04f87be82e70914451416f8b4a183c52a413f85d60e7c549860d14f9027e04f813f041e04840918700827f0acc04fc20f02e616340b981c7062605bc04f820f027e097409186f6827f071c03d81b7027e048c3948175073e0c020bac07b0e520e7c0be4173862629d404f81d482df027c16240f1874600ca04fc7b30f7e07443d08175048205cc04f81cb0f521f7c2c8825d041e06dc3db816f027e09c407887d50fb21b7c149805e82eb027c3e141738f7e027c0e5820f03a206dc120825f0f421cfc07987a902b203bc09f82f90faa16ec2de839f0b66299c2ee817502e611ac0f3828b03de1b7a04fc7b30ad60cfc0e587a903a21e84121873f01e6027c0b7c7bf04ba0c2c0b7823e8487156419f820f0ab2090c14584208487133c23f8479025e154410e83430841083e1918349041e07340e487a10f661f3c3d487dd0fbe090c1e683af070e1cfa107c7b306460d2406b81b7041e071c40287a10f7e1f3c3ef824306a1083e1a481b7041d0d461ca8a688693072c0e981d106920c8c1a6c1d30f850d263d087bf0f9e0a7c3d440bd80c202f2199c0a70bad0c8e26183130ade0c4c0e982be841f0c8c10787ce864b0154029801a86470b143df87cf0f52097412081ce86271efc08e873e83871efc0e187dc800b001406741b983721ea2185c7b303b21eda01cc159037600e404286e5126d0c2613585050c0213e2123c24716dd0c1e2ac82be833b02641df819c860302641df8a6b033b2c240ce8ae88573) (ReplayFast.packedGroup 6 0x2722065c03f070e08aa01fc03f00ee17d4001809905f60a8c58780aa807f17241b680770bea000c2c88099007d02b60018a5e81531eec0ec407d8ae6032438d812310dd00c61b78afc805f01f412980770202030c117802f0159000e0e881c7039a000c05480a7006222541d98adb037a17fc24680cb01a20ccc17d843f15c20084114818f004e058406987bd06be1c3443e8821029621fa069c87106be21ca068c031155607340658adb00060ecc24680a70bfe16740de83d1112a03443ba81170e1503460e6889507160dd41b980a7015207440e380d1022e1cd2068c5590e1a1c4c37686c301a2181c5238b6d0ada1c52068c71308de10e402285590a2e263c29c823d0dfa15b401083e515ae04f416182010502084419e8a34819700c444a81cd070a000c05380310bfe0f442ac8aab07162b6c1d9848d037a225405481d1038e06dc2c8833305f610fc5708021153208a40c7802702c2048c06580d106be1b72068c2210e59032e390835f0e3d00c600180a70152073404f822b005f094c03685c90202053c02285a08007049c1e8856d024e2aac06580d307660dd41b9836f000600bc036803101a207a42b940d183a2073424680d104a6071c21c83170baa12b4056846700e60ab45538a1106ae1464140403180621672093c0d3039a08aa069c0cb005e01b403b814f012a02b2065c9c3000601b406580730ae6049c0c8802c819700c4056402f839a00ba001c1cd000600be04f88950766123406989c5042e16441c2400384a6080c44a83b315562b6c1e8848d06de0dd40bd81db042216444e280d101962b7c0bf81f5163a000c173802f0a3e082a0bfc525055d05ee1018895039a05ec0568099070905ee1018aab06ea0dcc2e883d104a601b40e881c7039a01cc0bd817f014a08cc2ce8ad705960f4c05082ad05ce0a0429588ff13f1080e129806d039a080c03b822b809e08160918070840702b404c8095011e10820dec3710899040e08182bb037a0d420dfc1230575049612683d4820706ec0df818881ff06ec15840fb8a4a294a064c4c3024a03fc081856301f6019c24a825d037a090414385bb148e15244888367050e16f42ee80c9112e11c43fb83270fe9049607d889501fe040c2b1806704ba06f40928241050e16f42ee80c9051a1c5a092c12301fd040e07d80ff02062254091871c8207049438e87fb0206164442c80ff072e047a092c12501f6019c3fd8159020603fc12e81bd0022212423882a0824b1fec081859110b203fc4488395023d040e2b380ff81f60e1c17d85ad095e040c06d80e101fe0e6c0ce807514d503fe07d8387095e0bec033810315de21a414d870907a2156421f8229043a02642d6886707222bb410185ff06e2092c3078611004216942c1824701fe1fac032818f015a009c0b04103876a21ac1af848d10d103ee07d8a750205047e238824904b606fc44b40fb840a164419c826304560a4c1c382dd037a098407d815908e20a8408f8011053e0492130c22b05260e1c16e8241037a164419c8263040a17242c6838b11620492115c38702460b72102c567070e0b72101c86704f61c22033c3870b5a019c10284c3073a20e441088330406164440b42038ac6098428786210b0a048c101822b0de50e761da848c840b019c2d6820515de2082115c8950fc5081603385ad05362bbc09186f280cf019c1af84c3045616b4257839d0132081409186ee873b019c1af84c304560a6e1ce8aec845716b441e829b0ac6048c37a88950fca080c2de81210bba032441640678b220bec1e884c30ab208ac2d6806706be208a033c5ad051a207c1c984af00d61bb4125827b0c22160c07f806500ce10fc04c8aab0bfe1f8410e8229015a0dc4010859502c108ae2d6822b0b5a2024409855b02d506460c88aaa874b048c36943a38da6048c15883d10af215d43f943a183920aca1cfc56f04750e3e20881f4871b0854003405187b201421c4c4710dcd0e0623784710e950df637584750e490dee2b7800681030d1c0b58080804700940118b3a825f0d940974379809e0ac40df81fc86d70dac1e484bb098a28fa171c2f705c609ec17a4377843e248a164c241112d0466153855f053103c607881190ed6048c1c3884481e303c4381411981e21c0c08c88450b520b22185c22912ea02ea000c0010615070e00081c2837300040dc409f8002027a0e0c00103810da600089b086cb0004402436380022612133c00104cd0d8600088c686bb000445b4353800221821a8c0010fcd0d2e000875e869300044544347800220621a0c0010e0d0cee000885a8673000442b433580022152198c00110c90cb6000889a864b00043c743238002217a190c00110f50c7e00088348633000445643138002200a187c0010f210c1e000872a8603000445042fd8002220217cc001115d0bde00086cc85eb00043c342f380021dc2177c0010ed10bb6000877a85c700043ca42e1800221d216ec00110d90b4e000884c859f000442742c980022142162c0010fd10afe0008750857b00043fe42bb80021fc215cc00110010ade00087d8856700043d442b180021e82153c0010e210a6600087308527000438c427380021c8a135c0010e01097e0008728847700043ef423980021f52116c0010f9d07f600087dc83e7000441741e580021bda0ccc0011075)) (q (ReplayFast.packedGroup 6 0x44c1b28091014a0e4c124853f0c1e16941ed801d03fa027c00681db036e00941d08189016e09d412a8947042204e40464025822607f400a8179022607f400a809f0006009401482ec804b027c001801102260d9404880a50726092429f860f0b4a07f408481370326181c5238015001a0524065802b01860d7c01280e301c10096026851305f100360088091013e000c0db80c101b2035c01282e105760bb423a8aa114ea0054307818903fa16940ac817700120032012c0030182036406b80a50726004404881b7024207f40e5835d0592049c0948475058a22e406e8025062504a6008822c824f0bd415f829f0695048600a838106c20b2206cc0c1023a013a060c011014a024404f80030742074c0fe801501b2030415880df0726052409d40df8722052411d40db8b4a183c55040d983fa00a417182f505ee0afc0f3860e802303640fe801103a608aa06cc00301b211c4158405988e2016206cc0d901220294001801101be027c06d83930a7e181c5238015059a03860198b6d0475036e0c984af019503661d080b70023004404f40a58006036407180a50742074c0fe80f1013e105c0e980da81bf092c12486d281b707f400a8178814b0364052802501bd029619080250149036606d812103fa005406c81fd002a037a06dc09f059a0e8404f8215049a04840fe80150122000c13380f1082e14041b480e1026e07d40eb81270252036c14c412780660da40e2805904920682078c01505720c9418c8249021e05241968a6501e1038607086d305ee0a6408485a316d9038607080588243074c09081270b221082093c09f082e022c06c4121813e048420b82388243074c2108113036e024400181d301ae049c2b581210259049e093812d82460d02093c1b70122000c0e980d7067e04860908123060d048613881230531044e0e9804e81bf027c20b842081b30c84052c11d0649024603e81d3012201f42ac833f00d502461a6807c811709dc04880df06da044c52480d9014a022a08fc253031900a61c38028823724cc1bd408f84aa023a054c143015102f605e82008233132c5414111800606b2085c0030361019e0338014801f09240b44005801e0012071c5d101c5041e09182f681e30e4c1cb825e81c7038c00a835b03f903be0dc82b081d302dc0fe40e3836601aa06dc24b062a295203ec07d03f902fe1b583c901b602fa070c16f0211036e1e484b7097a28c2069c4c1033d03360758a0c819303ac501407d80fa159c027407d80fa12bc2ac80c903de001a064c07d01830b3404f407d8ab608ea030c2e5005900a6014834b074209bc1784029857e018417981bb082e0c94124839300520b3409f40618182156415f81590376105c192825101ea299417a8aa10c1e1694155835f005a019418782c7020e0dcc56c83df00c209e2016c02d036a0b74066877309220322016c02d050615cc069855300f9034e248802c8193032443740cd821615ca05bc015084101ae0278047823a00ca015c24d016d00360e082e080130954066806b01ee00ac2988af70bae09fc02383cb0012003411f402b819a035c008802b066a0cec162833106c60e54069402b819a00ac06bc24104920aea015c06b0022033420b80db01ae0b84015813a81af01ac00880cd082e036c06b80ef03c5035e06e80d7057503761ca8363112e09c423a812881b70bf4180831306060be4120836301a711d45b9404795ee011c2eb40d184fa04d40b1403b839200ec2bc89fe8077072415481c901d20864068803b0a0601c415881fd0476092c1cb838708e2156c29f817100650346289803a817f28b42598a2e8077084c0e4815703920a5c0e480d101a609d40c08b69043e088c1128207041206a406d803b048501d6177811704d500ee0588075017e0e6c175803a81b715e413a81c916d2093c11e8559092606042bb8365066e0e1c01984ab003208ea069c275029903460d280dc8197000c0ea408182d60d0202fc081063d0096065809f01a2017c1c3804f0132038c065809f01a6036c012815281b700540918175068209cc0b5812d04bd034e091826a80bf032c04f8099070e013c02f80d106b6034c091811881a70e1c02780990196048c04f80d1002a29d417d80b103ca036c07080a1053e0e8a068c09905f60ca4058405f81c60054078815b02a605ac091816500be05d2065c387009e01ac102402988e2156c0cd853e804b026401483bb02222af405880e1028900561c380cb004a0aec00a80d101a60a9c008806b0b22130c17082fd066a035e0b3815081a70344012838701960aec1248a750312040c52a8607098616440a8811b066903461c384af0261009609180cb070e29d408185670b22009412080d1060e0d0426182710531034600a8011082e03441c983950659034600a84af01960e1c53a81030ace034412e859101a611c401282410a7e047c3038353148e2444261833081a70904369801106ca073c15e40d18ace00540658a7506a2048c0f2801103e60e5408f8591068d0096012801500d6159c0918b790682047c1c983370016097a012c015019601ac1d24015802a130c04f838714ea032c08184af0afa035c090819d146611c40df86d2802b027c1c38a750196040c257836507b600542be80d714650056257838714ea032c081836507b6027c4f98015004a) (ReplayFast.packedGroup 6 0xbc08b8071011e04042e481f106de0db400c83550a3614ba00cc003008a012a00bc2150002000c00d8125002202ec006822904a6061c24384610c062914027801701560d3c4e24017809e2bcc075892504190046000807700c1003e006800104a6006c001818b06ee0e3c1d8400d8036029c000807b000e07f400180b70b5e02a4174814e800f01b4000c01b03fa013c000846b06ca0a2c02c4001809e0004003807902f1001e04f8010800300640088003001a09bc0928011000a006c0fe800307b602fc2548019001a09bc003803b0136013c00b801f0a4202cc05881ab00ba020c0008025019a0edc02d818300460c6a000c005003607f400183db017e124c008800d007601f4027812f000208ec1588033045a0e540074025803607f40278003098a032402d802c803f00445b4800c802f004401d8003004a055405940078036000c01a8006801b006c1ed8017000a01f40fe804f00060bb4170857d02a2035c1ca8a33001a290200cc011000a006c00184ab00fe0f6c00f401180d60184158801b000629941288365159a004400c82ff0265006600d807d03e62a84303858f009e0d2c1a38395049200640b3810d0926066404288f100590046001801b14ca0f6c1b282b100fa07f40dd8a330ade00bc01380110275009e013802f809e00ca013c003003629941b2807d07b607f415881bb146615bc1288acd009e036c5018af3004e105c06f80f0804f006c0fe81bb02b2024c03282aa803b0b3408d4017809e011a006c4b9003100160068435000601ac00b826d0076084c54e8235030200740028435046a010c4e1401d812e147c0d14017801a07e4024803c801b003400e829d005e0b34017800d003a0a74001812504de009c10a8297006e005c10683c10071005e01b800d003a0a74017821500060494113801704a60a5c29281f70a3e09bc1148a45046e013c0298a7906b200e41f1818d014207740f54039803607f450484bb140900de006801d053a00bc10a8003024a089c00b8253052e14940fb8a45009e00e40298a79006d00e6017800d003a0a7410a8027041a00da017c017001a007414e801b03fa00bc05b401d803600e4028801d0a56001a00ec051009a005c01c824f001a006c0018429015a0c2c00e80a300f60f8c22482d90639014601c8003024a085407d8296809b005c5a98039802e08ac00d800304ae01dc2c6830c806f000c500401780c2006c0358a6507b60d940fe801701fe00dc29580c5056500de10782b2802f006c03e8003146614ac512400d801a005c00d852b0719005e01b800d0036013c001852b007202042108003002d00e600680510456102c12b807700720132028c0030456095c03b818b00732c64080403780060504255804f0066003401b8443003601f40fe823b00a22dac30c85dd0a5600e414783ff00e2031404e4039803607f423780a500ae08b201bc443003601f40fe804f000611ac2058033007208ec028828f16d618642ee83ff00e2023401b809d0c96118c5b84051800603b201cc40b0036148c001803903da0e0c30181350a52078403140398036000c028830501a1003601c8003001a061405a400d8072102c00d804f0006003403483db002e1082034c04f0842013600d803702be042a006c01b00060034127804d00c100360018297007211ac0064039809e000c0438033014a01ac14b8069001b0ac41cf804f00660ebc00d807d03fa000c1248039056600345b440a5803607f42378471045a04441584087810e103c35989c4810f013c019806b00d3000c5758077022e01c202bc003016a01ec45e403d800602ca00dc06b126615dc001801b010e00b200dc49300ae00f45ac8215009e00cc00d823b00020c2415b4057814a000c02b826d05ae084c28c821f0462081c07285f880af029c05c845f0aee000c02b8311042a00d42478069082a0fba02bc0b90996117c0528577009e030424784110a5a140c019801b05620acc03780f301a9008e00182d1062e02cc01180568183045403040b980c215dc00184e108aa0a54113829702fa14a419783fa814f2994030c071009e0182052c197007601aa04fc00307ed0276001857d06f2095c03b858d011a039c51b406b80d6013e1c3804f00120812049cb3b09d22b72048cb1d0316104c301408d80ee095c0ae81af162e040201fc11d0e760d7c18740098aa6002200ac00315790026195808d007e29d4077801503fa0e1c0488093013a0022049c015012607f2048c03f011a0d0c1c38a75045a0ac415987c3053d02361c3804e803f136c05f81fc803b087459e400d81360092001c01d000600343de811d00060074046873c8007000c555809106de00b4001828915e20b1c053801e803b0074006837f011a000c1af8a4f0e75023604680910aea000a048c3d1000502360068a750195022e1be86d308e60e22009c0130fe611c423a87d0810301f40fe836507b6040c51940758842069c074406181fa05e2026ca6500ee0c32015c1fd009a00ac12f8117002a1cea026c01500e900ae03e808100fa07f408b801502d60bca014c3eb017223a2012c21d1615007e28f8060803b2d94001401182b212545b586190bba299c0798269049205240b981090556086c29d8393003e1394095400d8b52000e001800d013e011c04582048007000c15880030022))) (q (q (ReplayFast.packedGroup 4 0x6e2ce800080332b54000401787660002008c3990001003e1da8000801b0f44000400b887202f2003c491000100161e7800180360004002806b049e001c137803b00c203d403b8a65002e2cea003c00500d6001c027834b0002006c03e811707e201c427e805e800f000403580050036001c532800b07e200aa005c00b0019001e03580070002006c03e81fd001e004403882c109fa0064122801d021e0cc40b58318803b006c03e833b02d60cb200cc00500dd004608b800f800e013c133800100d6093c0068005003601f40fe8003027e0bbc17a8495048a145c3038a470a8a140c0078acd00560f9c016400f80360014035804f05de0034000807d05820964179816b0e750036006811d001a000408b807109fa078c160800f0021005e01482648023001400d807d059e0d4c0b58348801f0d7c0038005003601f418c82d312f20c8a006c007000a000400d807d009e04fc18782ef06be25e439d82f3001a0fc4176400d809e000427e8106800f0004027800703fe01d407184fd007e078a003c00100060a440008b4d01c6001402780eb0036000c0e18217140100160038001000a01dc00182e90059001e000800500ee001c047400584560854001801d003604941138a45002e0034003800104a600140fd8011001e02ec1ee848707d6) (ReplayFast.packedGroup 3 0x2c0401e4011823200b422c802900060b6402a80110146006a008c42f031600ec14e8039095900160168011005e007416d8004803b00b42178119005e00fc16f82b508ae003428f8525006a00740ef80c7011211940af803701420254019401d806a004400e80cf01f207840448017170100fe008802d05aa00161a28525000900de00180370316047c18b895305bd00f600182df054a01cc048403b83162c144b1403982be047a01bc003015d00061448000806b04140004033958e0002018c285000100be018800080572d9400040298ba20002013c28d000100960f48000804705b4000401f8b52000200ec8950001)) (q (ReplayFast.packedGroup 2 0xc00985270022006c00e819513ce278c06989e4803b27544e880d313a5006e00189f313ee27c44f789ed13be10ac0a34013939e27840ca89ea802327d44eb819513d1001600285cd005600342958525005a007c22c8011140e272c16d805500462a9c4fd40118026048c0454005805a116400180050022) (q (ReplayFast.packedGroup 1 0xa400f800700320dc40048a75001e03dc001800500422b5c00a82fb0b22026400080410636153c00588f90ba6003403386f902461f02006c00d000e) (ReplayFast.packedGroup 0 0xb8031003e0e140138025005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16927 : (runProg 6 (evenMask 217) (s16927,get4 s16927 0) p16927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h36 h44 h62 h72 h80 h84 h103 h104 h108 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u11 := (R u44 (R u16 (R u12 Z572 12) 16) 44)
  have u10 := (R u44 (R u16 (R u12 Z578 12) 16) 44)
  have u4 := (R u44 (R u16 (R u12 Z583 12) 16) 44)
  have u28 := (R u44 (R u16 (R u12 Z584 12) 16) 44)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s16927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1396,(R (R Z7332 u11 11) u28 28),Z1396,Z1396⟩,(R u49 Z2527 49),Z3861⟩,⟨⟨Z293,Z5738,Z293,Z293⟩,Z1604,Z2773,Z4354⟩,⟨⟨(R Z718 u80 80),Z6130,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1969,(R u124 Z2988 124),Z5122⟩,⟨⟨Z1134,Z6550,Z1134,Z1134⟩,(R u109 Z2323 109),Z3335,(R Z5270 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5535,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1486 93),(R Z7545 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2577 49),Z3886⟩,⟨⟨(R u103 Z346 103),Z5802,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u113 (R u65 Z1701 65) 113),(R u103 Z2827 103),Z4534⟩,⟨⟨(R u16 Z787 16),(R Z6228 u10 10),(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R u103 Z2028 103) u104 104),(R u124 Z3085 124),Z5159⟩,⟨⟨Z1183,Z6600,Z1183,Z1183⟩,(R u109 Z2362 109),Z3506,(R (R Z5322 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5583,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7836,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2617 113),Z4202⟩,⟨⟨Z455,(R (R Z5988 u4 4) u28 28),Z455,Z455⟩,Z1765,Z2856,Z5061⟩,⟨⟨(R Z930 u84 84),Z6410,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2180,Z3211,(R (R Z5204 u20 20) u84 84)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z6680,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u109 Z2424 109),Z3620,(R (R Z5369 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5693,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1557 29),(R u113 Z2713 113),(R (R Z4278 u20 20) u84 84)⟩,⟨⟨Z556,Z6054,Z556,Z556⟩,(R Z1867 u104 104),(R Z2892 u104 104),(R (R Z5087 u20 20) u84 84)⟩,⟨⟨(R u93 Z1082 93),Z6472,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u44 (R u12 Z2249 12) 44),Z3272,Z5231⟩,⟨⟨(R u93 Z1299 93),(R (R Z7216 u10 10) u28 28),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2510 113),Z3767,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1409,(R (R Z7349 u11 11) u28 28),Z1409,Z1409⟩,(R u49 Z2531 49),Z3874⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5746,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,Z1639,(R Z2782 u126 126),Z4378⟩,⟨⟨Z722,Z6152,Z722,Z722⟩,(R Z1973 u104 104),(R u124 Z3026 124),(R Z5138 u36 36)⟩,⟨⟨Z1143,Z6560,Z1143,Z1143⟩,(R u109 Z2328 109),Z3382,Z5281⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5546 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1490 93),(R Z7662 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2589 49),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u72 Z391 72),Z5838,(R u72 Z391 72),(R u72 Z391 72)⟩,(R Z1733 u36 36),(R u103 Z2832 103),Z4606⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z6274 u11 11),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,(R (R (R Z2053 u8 8) u36 36) u39 39),(R u124 Z3093 124),Z5173⟩,⟨⟨Z1193,(R Z6614 u104 104),Z1193,Z1193⟩,(R u45 Z2386 45),Z3540,(R (R Z5335 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5616 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u62 (R u29 Z1509 29) 62),(R (R (R Z2652 u20 20) u36 36) u60 60),Z4226⟩,⟨⟨Z502,(R Z6008 u4 4),Z502,Z502⟩,(R u103 Z1797 103),Z2864,Z5066⟩,⟨⟨(R Z959 u20 20),(R Z6420 u104 104),(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z2185 u108 108),(R Z3235 u61 61),Z5211⟩,⟨⟨(R u72 Z1235 72),(R Z6824 u4 4),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u16 Z2455 16),Z3639,(R (R (R Z5376 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5710 u36 36),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u29 Z1568 29),Z2731,(R (R Z4292 u20 20) u84 84)⟩,⟨⟨(R Z560 u76 76),Z6066,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1871,(R u113 Z2934 113),Z5097⟩,⟨⟨Z1099,Z6484,Z1099,Z1099⟩,(R u45 Z2301 45),(R u62 Z3280 62),Z5242⟩,⟨⟨(R (R Z1330 u10 10) u28 28),(R Z7224 u10 10),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,(R u113 Z2514 113),Z3799,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5520,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u124 Z1443 124),(R Z7493 u104 104),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2553 113),Z3878⟩,⟨⟨(R u72 Z331 72),(R Z5760 u36 36),(R u72 Z331 72),(R u72 Z331 72)⟩,Z1654,(R Z2786 u126 126),Z4418⟩,⟨⟨(R Z772 u80 80),(R Z6194 u10 10),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u103 Z2015 103),(R u124 Z3031 124),Z5143⟩,⟨⟨Z1147,(R Z6572 u104 104),Z1147,Z1147⟩,(R u45 Z2334 45),Z3465,Z5298⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5555,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1494 93),Z7678,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2603 113),Z4146⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5865,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,Z1749,Z2841,Z4694⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2116 109),(R u109 (R u93 Z3147 93) 109),Z5186⟩,⟨⟨Z1198,Z6654,Z1198,Z1198⟩,(R u109 Z2409 109),Z3575,(R (R Z5345 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5643,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1529 93),Z2660,(R (R Z4254 u20 20) u84 84)⟩,⟨⟨(R Z507 u76 76),(R Z6020 u4 4),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u103 Z1809 103),Z2871,Z5072⟩,⟨⟨(R Z983 u84 84),Z6432,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2232,Z3259,Z5217⟩,⟨⟨(R u72 Z1243 72),(R Z7043 u10 10),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3651,(R (R Z5386 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z284 72),Z5718,(R u72 Z284 72),(R u72 Z284 72)⟩,(R u93 Z1582 93),(R u62 Z2749 62),(R (R Z4298 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6078,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 (R u103 Z1911 103) 109),(R u62 Z2953 62),Z5106⟩,⟨⟨Z1114,(R Z6512 u28 28),Z1114,Z1114⟩,(R u109 Z2315 109),Z3299,Z5253⟩,⟨⟨Z1353,(R Z7232 u10 10),Z1353,Z1353⟩,(R u113 Z2518 113),Z3818,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1469 29),(R Z7540 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2557 113),Z3882⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5796,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,(R Z1658 u80 80),(R u103 Z2816 103),Z4486⟩,⟨⟨(R u16 Z780 16),(R (R Z6204 u10 10) u104 104),(R u16 Z780 16),(R u16 Z780 16)⟩,(R (R u103 Z2024 103) u104 104),(R u124 Z3035 124),(R Z5152 u36 36)⟩,⟨⟨Z1167,Z6584,Z1167,Z1167⟩,(R u109 Z2356 109),Z3493,Z5309⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5571,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1498 93),(R Z7803 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2613 113),(R (R Z4190 u20 20) u84 84)⟩,⟨⟨(R u65 Z440 65),(R (R Z5966 u4 4) u11 11),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1756,Z2847,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R Z906 u20 20),Z6382,(R Z906 u20 20),(R Z906 u20 20)⟩,Z2133,(R u62 (R Z3179 u61 61) 62),(R (R Z5199 u20 20) u84 84)⟩,⟨⟨Z1203,Z6664,Z1203,Z1203⟩,(R u109 Z2420 109),Z3613,(R (R Z5359 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5671 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1553,(R u124 Z2671 124),(R (R Z4266 u20 20) u84 84)⟩,⟨⟨Z550,(R Z6036 u10 10),Z550,Z550⟩,Z1854,(R Z2887 u104 104),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u29 Z1044 29),Z6454,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2239 u108 108),Z3264,(R Z5225 u36 36)⟩,⟨⟨(R u29 Z1255 29),(R Z7087 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2506 113),Z3725,(R (R Z5403 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z5732,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u93 Z1592 93),Z2763,Z4316⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6086,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1940,(R u124 Z2976 124),Z5111⟩,⟨⟨Z1122,(R Z6538 u104 104),Z1122,Z1122⟩,(R u109 Z2319 109),(R u124 Z3309 124),Z5262⟩,⟨⟨Z1360,(R (R (R Z7240 u10 10) u28 28) u104 104),Z1360,Z1360⟩,(R u49 Z2523 49),Z3830,(R Z5468 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5494,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1402,(R Z7338 u11 11),Z1402,Z1402⟩,(R u49 Z2528 49),Z3866⟩,⟨⟨Z298,Z5739,Z298,Z298⟩,Z1606,Z2776,Z4366⟩,⟨⟨(R Z719 u80 80),Z6132,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1970,Z2999,Z5123⟩,⟨⟨Z1137,Z6552,Z1137,Z1137⟩,(R u109 Z2324 109),Z3337,Z5278⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1487 93),Z7626,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2578 49),Z4122⟩,⟨⟨(R u72 Z380 72),Z5807,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u113 (R u65 Z1704 65) 113),Z2828,Z4538⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z6242 u11 11),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,(R u103 Z2029 103),(R u124 Z3087 124),Z5160⟩,⟨⟨Z1184,(R Z6608 u104 104),Z1184,Z1184⟩,(R u109 Z2364 109),Z3528,(R (R (R Z5330 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5599,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1505 29),Z7845,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2628,Z4206⟩,⟨⟨Z491,(R Z5992 u4 4),Z491,Z491⟩,(R (R Z1788 u36 36) u39 39),Z2857,Z5062⟩,⟨⟨(R Z932 u84 84),Z6412,(R Z932 u84 84),(R Z932 u84 84)⟩,Z2182,Z3216,(R (R Z5207 u20 20) u84 84)⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z6748 u4 4) u10 10) u11 11),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,Z2435,Z3632,(R (R Z5372 u20 20) u84 84)⟩⟩,⟨⟨⟨Z244,Z5698,Z244,Z244⟩,(R u29 Z1564 29),(R u113 Z2714 113),(R (R Z4280 u20 20) u84 84)⟩,⟨⟨Z557,Z6056,Z557,Z557⟩,(R Z1868 u108 108),(R u49 Z2895 49),Z5091⟩,⟨⟨(R u93 Z1083 93),Z6474,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u44 (R u12 Z2255 12) 44),Z3273,Z5234⟩,⟨⟨Z1304,(R Z7217 u10 10),Z1304,Z1304⟩,(R u113 Z2511 113),Z3793,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1410,(R (R Z7372 u11 11) u104 104),Z1410,Z1410⟩,(R u113 Z2549 113),Z3875⟩,⟨⟨(R u72 Z328 72),Z5749,(R u72 Z328 72),(R u72 Z328 72)⟩,Z1641,Z2783,Z4394⟩,⟨⟨Z724,(R (R Z6172 u10 10) u11 11),Z724,Z724⟩,(R Z1974 u104 104),(R u124 Z3028 124),Z5139⟩,⟨⟨Z1144,Z6566,Z1144,Z1144⟩,Z2329,Z3385,Z5284⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5552,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1491 93),(R Z7663 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2590 49),Z4130⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5843,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,(R Z1734 u36 36),(R u103 Z2833 103),Z4608⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R Z2055 u8 8) u36 36) u39 39),(R u124 Z3096 124),Z5178⟩,⟨⟨Z1195,(R Z6616 u104 104),Z1195,Z1195⟩,(R u45 Z2394 45),Z3547,(R (R Z5336 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5624,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u62 (R u29 Z1510 29) 62),(R (R (R Z2653 u20 20) u36 36) u60 60),Z4234⟩,⟨⟨Z503,(R Z6010 u4 4),Z503,Z503⟩,(R u103 Z1798 103),Z2867,Z5067⟩,⟨⟨(R Z960 u20 20),Z6426,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2189,(R Z3237 u61 61),Z5213⟩,⟨⟨(R u72 Z1237 72),(R (R Z6834 u4 4) u28 28),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R (R Z2482 u104 104) u108 108),Z3642,(R (R (R Z5377 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z5711 u36 36),(R u72 Z275 72),(R u72 Z275 72)⟩,(R u29 Z1569 29),Z2734,(R (R Z4294 u20 20) u84 84)⟩,⟨⟨(R Z561 u76 76),Z6068,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u109 (R u103 Z1899 103) 109),(R u113 Z2939 113),Z5098⟩,⟨⟨Z1107,Z6489,Z1107,Z1107⟩,(R u45 Z2305 45),(R u124 Z3295 124),Z5243⟩,⟨⟨Z1347,(R (R Z7227 u10 10) u28 28),Z1347,Z1347⟩,(R u113 Z2515 113),Z3811,(R Z5454 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u124 Z1446 124),(R (R Z7514 u28 28) u104 104),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2554 113),Z3879⟩,⟨⟨(R u72 Z332 72),(R Z5769 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,(R Z1655 u80 80),Z2787,Z4426⟩,⟨⟨(R Z773 u80 80),(R Z6196 u10 10),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u103 Z2016 103),(R u124 Z3032 124),Z5144⟩,⟨⟨Z1148,Z6578,Z1148,Z1148⟩,(R u62 (R u45 Z2335 45) 62),Z3488,Z5299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1495 93),Z7681,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2604 113),Z4162⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R Z5954 u4 4),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,Z1751,Z2843,Z4696⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2121 109),(R u109 (R u93 Z3150 93) 109),(R (R Z5194 u20 20) u84 84)⟩,⟨⟨Z1199,Z6656,Z1199,Z1199⟩,(R u109 (R u103 Z2410 103) 109),Z3589,(R (R Z5347 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5654,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u93 Z1531 93),(R u124 Z2662 124),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨(R Z508 u76 76),(R Z6024 u4 4),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1815,Z2873,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R Z985 u84 84),Z6434,(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z2236 u108 108),Z3260,Z5222⟩,⟨⟨(R u72 Z1247 72),(R (R Z7045 u10 10) u104 104),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3675,(R (R Z5397 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5719,(R u72 Z285 72),(R u72 Z285 72)⟩,(R u93 Z1583 93),Z2750,(R (R Z4300 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6080,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u109 (R u103 Z1912 103) 109),(R u62 Z2965 62),Z5108⟩,⟨⟨Z1116,(R Z6516 u28 28),Z1116,Z1116⟩,(R u109 Z2316 109),Z3300,(R Z5258 u36 36)⟩,⟨⟨Z1354,(R Z7233 u10 10),Z1354,Z1354⟩,(R u113 Z2519 113),Z3823,Z5460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7541 u104 104),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2558 113),Z3883⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5797,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,(R u49 (R u1 Z1669 1) 49),(R u103 Z2819 103),Z4498⟩,⟨⟨(R u16 Z781 16),(R Z6212 u10 10),(R u16 Z781 16),(R u16 Z781 16)⟩,(R (R u103 Z2025 103) u104 104),Z3051,(R Z5153 u36 36)⟩,⟨⟨Z1170,Z6588,Z1170,Z1170⟩,(R u109 Z2357 109),Z3495,(R (R (R Z5317 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1499 93),(R Z7804 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2614 113),(R (R Z4192 u20 20) u84 84)⟩,⟨⟨(R u65 Z441 65),(R Z5980 u4 4),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1761,Z2850,Z5058⟩,⟨⟨(R Z907 u20 20),Z6384,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2136,(R u62 (R Z3180 u61 61) 62),(R (R Z5201 u20 20) u84 84)⟩,⟨⟨Z1205,Z6673,Z1205,Z1205⟩,(R u109 Z2421 109),Z3614,(R (R (R Z5363 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5675,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1554 29),(R Z2677 u84 84),(R (R Z4270 u20 20) u84 84)⟩,⟨⟨Z551,Z6046,Z551,Z551⟩,Z1860,(R Z2889 u104 104),(R (R (R Z5078 u20 20) u36 36) u84 84)⟩,⟨⟨(R u93 Z1070 93),Z6456,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2240 u108 108),(R u62 Z3266 62),Z5226⟩,⟨⟨(R u93 Z1281 93),Z7166,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2507 113),Z3756,(R (R Z5404 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5733,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u93 Z1593 93),Z2764,Z4318⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6088,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1943,Z2982,Z5114⟩,⟨⟨Z1124,(R Z6540 u104 104),Z1124,Z1124⟩,(R u109 Z2320 109),Z3310,Z5263⟩,⟨⟨Z1375,(R (R Z7243 u10 10) u28 28),Z1375,Z1375⟩,(R u49 Z2524 49),Z3847,(R Z5472 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5499,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1406,(R (R (R Z7345 u11 11) u28 28) u104 104),Z1406,Z1406⟩,(R u49 Z2529 49),Z3868⟩,⟨⟨Z300,Z5742,Z300,Z300⟩,(R u16 Z1626 16),Z2779,Z4370⟩,⟨⟨(R Z720 u80 80),Z6136,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1971 u104 104),Z3018,Z5127⟩,⟨⟨Z1140,Z6554,Z1140,Z1140⟩,(R u109 Z2325 109),Z3339,Z5279⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5537,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1488 93),(R Z7638 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2579 49),Z4124⟩,⟨⟨(R u72 Z382 72),Z5810,(R u72 Z382 72),(R u72 Z382 72)⟩,(R u113 (R u65 Z1705 65) 113),(R u103 Z2830 103),Z4550⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z6246 u11 11),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,Z2044,(R u124 Z3089 124),Z5161⟩,⟨⟨Z1187,(R Z6610 u104 104),Z1187,Z1187⟩,(R u45 Z2383 45),Z3531,(R (R Z5331 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5604,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u62 (R u29 Z1507 29) 62),(R (R Z2649 u36 36) u60 60),Z4210⟩,⟨⟨Z492,(R Z5996 u4 4),Z492,Z492⟩,(R Z1789 u36 36),Z2859,(R Z5063 u36 36)⟩,⟨⟨(R Z933 u84 84),Z6416,(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z2183 u108 108),(R Z3233 u61 61),Z5208⟩,⟨⟨Z1229,(R (R (R Z6753 u4 4) u10 10) u28 28),Z1229,Z1229⟩,(R u44 (R u16 Z2453 16) 44),Z3633,(R (R (R Z5373 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨Z247,Z5701,Z247,Z247⟩,(R u29 Z1566 29),(R u113 Z2719 113),(R (R Z4288 u20 20) u84 84)⟩,⟨⟨Z558,Z6062,Z558,Z558⟩,(R (R Z1869 u104 104) u108 108),(R u49 Z2902 49),(R Z5092 u36 36)⟩,⟨⟨Z1091,Z6476,Z1091,Z1091⟩,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R u62 Z3278 62),Z5236⟩,⟨⟨Z1307,(R (R Z7219 u10 10) u104 104),Z1307,Z1307⟩,(R u113 Z2512 113),Z3794,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5516,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1411,(R Z7383 u11 11),Z1411,Z1411⟩,(R u113 Z2551 113),Z3876⟩,⟨⟨(R u72 Z329 72),(R Z5756 u36 36),(R u72 Z329 72),(R u72 Z329 72)⟩,Z1647,(R Z2784 u126 126),Z4398⟩,⟨⟨(R Z750 u11 11),(R Z6184 u10 10),(R Z750 u11 11),(R Z750 u11 11)⟩,Z1975,(R u124 Z3029 124),Z5141⟩,⟨⟨Z1145,Z6568,Z1145,Z1145⟩,(R u45 Z2331 45),Z3456,Z5292⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1492 93),Z7673,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2591 49),Z4134⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5846,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,(R Z1735 u36 36),Z2835,Z4658⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6354,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2110 109),(R u124 (R Z3099 u108 108) 124),Z5179⟩,⟨⟨Z1196,(R Z6620 u104 104),Z1196,Z1196⟩,(R u45 Z2395 45),Z3566,(R (R Z5339 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5633,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1527 93),(R (R (R Z2654 u20 20) u36 36) u60 60),Z4238⟩,⟨⟨Z504,(R Z6012 u4 4),Z504,Z504⟩,Z1799,Z2868,Z5068⟩,⟨⟨Z979,Z6428,Z979,Z979⟩,(R u44 Z2197 44),Z3246,Z5215⟩,⟨⟨(R u72 Z1241 72),(R Z6877 u4 4),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3644,(R (R Z5383 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5712 u36 36),(R u72 Z276 72),(R u72 Z276 72)⟩,(R u93 Z1580 93),(R u62 Z2742 62),(R (R Z4296 u20 20) u84 84)⟩,⟨⟨(R Z562 u76 76),(R Z6070 u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u109 Z1905 109),Z2942,Z5104⟩,⟨⟨Z1108,(R Z6496 u28 28),Z1108,Z1108⟩,(R u109 Z2313 109),(R u124 Z3296 124),Z5249⟩,⟨⟨Z1348,(R Z7228 u10 10),Z1348,Z1348⟩,(R u113 Z2516 113),Z3813,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5523,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u124 Z1452 124),(R Z7523 u104 104),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2555 113),Z3880⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5779 u36 36),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,(R Z1656 u80 80),Z2796,Z4454⟩,⟨⟨(R Z774 u80 80),(R Z6200 u10 10),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u103 Z2021 103),(R u124 Z3033 124),Z5147⟩,⟨⟨Z1154,Z6580,Z1154,Z1154⟩,(R u62 (R u45 Z2337 45) 62),Z3489,Z5303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5567,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1496 93),(R Z7692 u28 28),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2605 113),Z4174⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R Z5956 u4 4),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,Z1753,Z2844,Z4706⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2122 109),(R u109 (R u93 Z3151 93) 109),(R (R Z5197 u20 20) u84 84)⟩,⟨⟨Z1200,Z6658,Z1200,Z1200⟩,(R u109 Z2412 109),Z3591,(R (R Z5348 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5658,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 Z1532 93),(R u124 Z2665 124),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R Z509 u76 76),Z6030,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1847,Z2875,(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R Z986 u84 84),Z6445,(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z2237 u108 108),Z3261,Z5223⟩,⟨⟨(R Z1249 u84 84),(R Z7048 u10 10),(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R u49 Z2490 49),Z3689,(R (R Z5398 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z286 72),Z5720,(R u72 Z286 72),(R u72 Z286 72)⟩,(R u93 Z1590 93),(R u62 Z2754 62),(R (R Z4310 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6082,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1936,(R Z2970 u60 60),Z5109⟩,⟨⟨Z1117,Z6534,Z1117,Z1117⟩,(R u109 Z2317 109),(R u124 Z3307 124),Z5259⟩,⟨⟨Z1355,(R Z7235 u10 10),Z1355,Z1355⟩,(R u113 Z2521 113),Z3826,(R Z5464 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5531,Z35,Z35⟩,⟨(R u93 Z1484 93),(R Z7543 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2575,Z3884⟩,⟨⟨(R u103 Z341 103),Z5798,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u49 (R u1 Z1675 1) 49),(R u103 Z2821 103),Z4510⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z6216 u10 10),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,(R (R u103 Z2026 103) u104 104),(R u124 Z3080 124),(R Z5156 u36 36)⟩,⟨⟨Z1172,Z6596,Z1172,Z1172⟩,(R u109 Z2359 109),Z3498,(R (R Z5318 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5576,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1500,(R Z7808 u104 104),Z1500,Z1500⟩,(R u113 Z2615 113),Z4194⟩,⟨⟨(R u65 Z446 65),(R Z5982 u4 4),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1762,Z2852,Z5059⟩,⟨⟨Z926,Z6386,Z926,Z926⟩,(R u44 Z2150 44),(R u62 (R Z3181 u61 61) 62),(R (R Z5202 u20 20) u84 84)⟩,⟨⟨Z1210,Z6674,Z1210,Z1210⟩,(R u109 (R u103 Z2422 103) 109),Z3615,(R (R Z5367 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5679,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1555 29),(R u49 Z2682 49),(R (R Z4272 u20 20) u84 84)⟩,⟨⟨Z554,Z6048,Z554,Z554⟩,(R (R Z1865 u104 104) u108 108),(R Z2890 u104 104),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R u93 Z1076 93),Z6460,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u44 Z2243 44),(R u62 Z3267 62),Z5228⟩,⟨⟨(R u93 Z1286 93),(R (R Z7207 u10 10) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2508 113),Z3763,(R (R Z5408 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z5734,Z290,Z290⟩,(R u93 Z1594 93),Z2770,Z4334⟩,⟨⟨Z671,Z6092,Z671,Z671⟩,Z1948,(R u124 Z2986 124),Z5116⟩,⟨⟨Z1132,Z6546,Z1132,Z1132⟩,(R u109 Z2321 109),(R Z3314 u126 126),Z5264⟩,⟨⟨(R (R Z1383 u11 11) u28 28),(R Z7283 u10 10),(R (R Z1383 u11 11) u28 28),(R (R Z1383 u11 11) u28 28)⟩,(R u49 Z2525 49),Z3854,Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1408,(R (R Z7348 u11 11) u28 28),Z1408,Z1408⟩,(R u49 Z2530 49),Z3873⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5743,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R Z1628 u28 28),(R Z2781 u126 126),Z4374⟩,⟨⟨(R Z721 u80 80),Z6150,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1972 u104 104),(R Z3020 u60 60),Z5133⟩,⟨⟨Z1142,Z6556,Z1142,Z1142⟩,(R u109 Z2326 109),Z3375,Z5280⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5541,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1489 93),(R Z7661 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2588 49),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u72 Z385 72),Z5813,(R u72 Z385 72),(R u72 Z385 72)⟩,Z1712,Z2831,(R Z4556 u36 36)⟩,⟨⟨(R u16 Z793 16),(R Z6256 u11 11),(R u16 Z793 16),(R u16 Z793 16)⟩,(R (R (R Z2052 u8 8) u36 36) u39 39),(R u124 Z3091 124),Z5164⟩,⟨⟨Z1190,(R Z6612 u104 104),Z1190,Z1190⟩,(R u45 Z2385 45),Z3536,(R (R Z5334 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5612 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1508 29),(R (R Z2651 u20 20) u36 36),Z4212⟩,⟨⟨Z495,(R (R Z5998 u4 4) u104 104),Z495,Z495⟩,(R u103 Z1796 103),Z2862,Z5064⟩,⟨⟨(R Z958 u20 20),(R Z6418 u104 104),(R Z958 u20 20),(R Z958 u20 20)⟩,(R Z2184 u108 108),(R Z3234 u61 61),Z5209⟩,⟨⟨(R u72 Z1230 72),(R (R Z6798 u4 4) u104 104),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u44 (R u16 Z2454 16) 44),Z3635,(R (R (R Z5375 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5708 u36 36),Z267,Z267⟩,(R u29 Z1567 29),(R u113 Z2720 113),(R (R Z4290 u20 20) u84 84)⟩,⟨⟨(R Z559 u76 76),Z6064,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1870 u104 104) u108 108),(R u113 Z2933 113),Z5093⟩,⟨⟨Z1095,Z6480,Z1095,Z1095⟩,(R u45 Z2297 45),(R u62 Z3279 62),Z5238⟩,⟨⟨Z1316,(R Z7222 u10 10),Z1316,Z1316⟩,(R u113 Z2513 113),Z3795,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1440,(R Z7391 u11 11),Z1440,Z1440⟩,(R u113 Z2552 113),Z3877⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5757 u36 36),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,(R Z1653 u80 80),(R Z2785 u126 126),Z4406⟩,⟨⟨(R Z771 u80 80),(R Z6188 u10 10),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1976 u104 104),(R u124 Z3030 124),Z5142⟩,⟨⟨Z1146,(R Z6570 u104 104),Z1146,Z1146⟩,(R u62 (R u45 Z2332 45) 62),Z3460,Z5293⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5554,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1493 93),Z7674,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2602 113),Z4138⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z5856,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,(R Z1736 u36 36),Z2840,Z4678⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6356,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2115 109),(R u124 (R Z3102 u108 108) 124),Z5183⟩,⟨⟨Z1197,(R Z6624 u104 104),Z1197,Z1197⟩,(R u45 Z2398 45),Z3574,(R (R (R Z5342 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5638,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1528 93),(R u124 Z2659 124),Z4250⟩,⟨⟨(R Z506 u76 76),(R Z6016 u4 4),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u103 Z1808 103),Z2870,Z5069⟩,⟨⟨Z980,Z6430,Z980,Z980⟩,Z2229,Z3258,Z5216⟩,⟨⟨Z1242,(R (R Z7042 u10 10) u28 28),Z1242,Z1242⟩,(R (R Z2485 u80 80) u104 104),Z3649,(R (R Z5385 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5713 u36 36),(R u72 Z277 72),(R u72 Z277 72)⟩,(R u93 Z1581 93),(R u62 Z2748 62),(R (R Z4297 u20 20) u84 84)⟩,⟨⟨(R Z563 u76 76),(R Z6072 u104 104),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u109 Z1906 109),Z2946,(R Z5105 u36 36)⟩,⟨⟨Z1111,(R (R Z6504 u28 28) u104 104),Z1111,Z1111⟩,(R u109 Z2314 109),(R u124 Z3297 124),Z5251⟩,⟨⟨Z1349,(R (R Z7230 u10 10) u104 104),Z1349,Z1349⟩,(R u113 Z2517 113),Z3816,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z7531 u104 104),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 Z2556 113),Z3881⟩,⟨⟨(R u72 Z334 72),(R Z5782 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,(R Z1657 u80 80),(R Z2810 u39 39),Z4466⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z6202 u10 10) u104 104),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,(R u103 Z2022 103),(R u124 Z3034 124),(R Z5148 u36 36)⟩,⟨⟨Z1155,Z6582,Z1155,Z1155⟩,(R u62 (R u45 Z2339 45) 62),Z3491,Z5306⟩⟩,⟨⟨⟨Z88,Z5568,Z88,Z88⟩,⟨(R u93 Z1497 93),(R Z7729 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2612 113),Z4186⟩,⟨⟨(R u65 Z434 65),(R Z5958 u4 4),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1755,Z2846,Z4718⟩,⟨⟨Z883,(R Z6370 u104 104),Z883,Z883⟩,(R u109 Z2128 109),(R u62 Z3169 62),(R (R (R Z5198 u20 20) u36 36) u84 84)⟩,⟨⟨Z1201,Z6660,Z1201,Z1201⟩,(R u109 (R u103 Z2419 103) 109),Z3596,(R (R Z5358 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5667 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u93 Z1534 93),(R u124 Z2668 124),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R Z511 u76 76),(R Z6034 u10 10),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1848,Z2877,(R (R Z5076 u20 20) u84 84)⟩,⟨⟨Z1042,(R Z6450 u28 28),Z1042,Z1042⟩,(R Z2238 u108 108),Z3263,Z5224⟩,⟨⟨Z1254,(R Z7050 u10 10),Z1254,Z1254⟩,(R u49 Z2505 49),Z3691,(R (R Z5399 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5724,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u93 Z1591 93),Z2757,Z4314⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6084,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1937,(R u124 Z2975 124),Z5110⟩,⟨⟨Z1119,Z6536,Z1119,Z1119⟩,(R u109 Z2318 109),(R u124 Z3308 124),Z5261⟩,⟨⟨Z1356,(R Z7236 u10 10),Z1356,Z1356⟩,Z2522,Z3829,(R Z5467 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5533,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1485 93),(R Z7544 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2576 49),Z3885⟩,⟨⟨(R u103 Z344 103),Z5801,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u113 (R u65 Z1695 65) 113),(R u103 Z2823 103),Z4518⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z6224 u10 10),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,(R (R u103 Z2027 103) u104 104),(R u124 Z3083 124),Z5158⟩,⟨⟨Z1181,Z6598,Z1181,Z1181⟩,(R u109 Z2360 109),Z3501,(R (R Z5320 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5580,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1502 29),Z7833,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2616 113),Z4198⟩,⟨⟨(R u65 Z447 65),(R Z5984 u4 4),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1763,Z2853,Z5060⟩,⟨⟨Z927,Z6397,Z927,Z927⟩,Z2171,(R u62 (R Z3182 u61 61) 62),(R (R Z5203 u20 20) u84 84)⟩,⟨⟨Z1216,Z6676,Z1216,Z1216⟩,(R u109 (R u103 Z2423 103) 109),Z3619,(R (R Z5368 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5688,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1556 29),(R u113 Z2708 113),(R (R (R Z4276 u20 20) u36 36) u84 84)⟩,⟨⟨Z555,Z6050,Z555,Z555⟩,(R (R Z1866 u104 104) u108 108),(R Z2891 u104 104),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u93 Z1077 93),(R Z6464 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u44 (R u12 Z2246 12) 44),(R u62 Z3268 62),Z5230⟩,⟨⟨(R u93 Z1287 93),(R Z7215 u10 10),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2509 113),Z3765,(R (R Z5411 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5737,Z291,Z291⟩,(R u93 Z1595 93),Z2772,Z4336⟩,⟨⟨(R Z696 u10 10),(R Z6106 u11 11),(R Z696 u10 10),(R Z696 u10 10)⟩,Z1967,(R u124 Z2987 124),(R Z5117 u36 36)⟩,⟨⟨Z1133,Z6548,Z1133,Z1133⟩,(R u109 Z2322 109),Z3318,Z5267⟩,⟨⟨Z1394,(R (R Z7312 u11 11) u104 104),Z1394,Z1394⟩,(R u49 Z2526 49),Z3856,Z5477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16927 ok16927)
