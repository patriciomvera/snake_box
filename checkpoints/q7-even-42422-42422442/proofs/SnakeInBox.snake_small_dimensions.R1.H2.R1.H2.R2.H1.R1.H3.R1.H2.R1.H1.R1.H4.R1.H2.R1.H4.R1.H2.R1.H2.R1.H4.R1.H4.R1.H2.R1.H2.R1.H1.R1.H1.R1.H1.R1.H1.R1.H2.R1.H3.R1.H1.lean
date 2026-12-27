import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28685 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7084252369413516525592) (lf 155653) (lf 155653)) (node (lf 125356406571173) (lf 114360350629926) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026937276696404100) (lf 108864805060676) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577781927)) (node (node (lf 13624254603) (lf 8855301933377975222302) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 7969732104954111623176) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 7969885243834116915238) (lf 132506252353681) (lf 132506252353681)) (lf 141303419314385)) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 972854491231944716) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 8560262135479863541828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073)) (node (node (lf 31337759301641) (lf 1107970729612066824) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 10066722838) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 778271) (lf 3473761))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 114362498113606) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 15570960488) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059)) (node (node (lf 95118293049477) (lf 95669054717996) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 7969822176946659196936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 972886377069330480) (lf 64327403610181) (lf 64327403610181)) (lf 16443662517)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 108861181181966) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438467608) (lf 9003056051943247773766) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3506477)) (node (node (lf 119309428007063) (lf 747682759824424974) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 1153003976569258006) (lf 4094074909) (lf 4094074909)) (lf 123709890961617) (lf 3219847))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (node (lf 7046897673) (lf 8559919828922833928200) (lf 7046897673) (lf 7046897673)) (node (lf 128107668906183) (lf 135255768875116) (lf 128107668906183) (lf 128107668906183)) (lf 7584211051)) (node (node (lf 96217938927759) (lf 109962706092076) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695672337) (lf 1044949471886901256) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771093) (lf 1071984262045827120) (lf 134704738771093) (lf 134704738771093)) (lf 17248985277)) (node (node (lf 17044108140551) (lf 131954281152576) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651826838) (lf 1152999578522746894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 8781713156148537688168) (lf 778323) (lf 778323)) (lf 3522881)) (node (node (lf 1269907) (lf 738675561106538518) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 13959987236) (lf 4228309039) (lf 4228309039)) (lf 1990891) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 117658213859356) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238059478307651596) (lf 7969669054559328321544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 8560118002699601379364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856913457)) (node (node (lf 1225005488064806920) (lf 8855301942174068244526) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93089501971846011145191444) (lf 936831195260567564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 1071971072872398904) (lf 65426780905495) (lf 65426780905495)) (lf 3219847)) (node (node (lf 118208171532435) (lf 1835104) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 127553281785876) (lf 106115288703129) (lf 106115288703129)) (lf 6510321693) (lf 3490127)) (node (node (lf 10551960982613777399830) (lf 15972917358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 13288128560) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15369543845) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 7895981166252251250712) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 101165472088112) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 129755526299716) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 13282160193960349040712)) (node (node (lf 7453250302387237781643) (lf 116558836432926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 936839991085285384) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429430928) (lf 114361557778480) (lf 131956429430928) (lf 131956429430928)) (lf 1153054011731804368)) (node (node (lf 29139004497941) (lf 7896107282434980642868) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 936857583540027404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 9445777908613570691140) (lf 1777753) (lf 1777753)) (lf 3473693)) (node (node (lf 48929945329673) (lf 738675560435449868) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 118757322850326) (lf 1548443) (lf 1548443)) (lf 123160269340830) (lf 3195235))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 1071965571220619334) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 16510484598) (lf 57729259986953) (lf 57729259986953)) (lf 1071986469458493610)) (node (node (lf 774704907479523466) (lf 8264952087519248678956) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695688749) (lf 7969876220142187741192) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 1153030364848504880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443416757)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 129751902421006) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 9445804931310846591046) (lf 123709622509769) (lf 123709622509769)) (lf 3391797)) (node (node (lf 119309428007049) (lf 114359612325902) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 9076626829067826954262) (lf 12953559197) (lf 12953559197)) (lf 9445746397716005191888) (lf 6641512492847125954576))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 639585917098639368) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 747687701318516772) (lf 128107132035269) (lf 128107132035269)) (lf 132507192058031)) (node (node (lf 711647915559436422) (lf 117659287601196) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62126769446929) (lf 8707836055084459556872) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406084) (lf 1071986461069115440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753864851644)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 1071971070053826574) (lf 3825655861) (lf 3825655861)) (lf 1810635) (lf 3162439)) (node (node (lf 10478164998020038606868) (lf 114359612391446) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 135250937036836) (lf 12953575599) (lf 12953575599)) (lf 7047258181) (lf 7822194185559232315408))) (node (node (node (lf 110511187370117) (lf 1277980) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 101164197019656) (lf 130303739125925) (lf 130303739125925)) (node (lf 15705137290) (lf 8560181053094384680996) (lf 15705137290) (lf 15705137290)) (lf 70926084186161)) (node (node (lf 114908697059465) (lf 109962840309806) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740197) (lf 101164465455116) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 936857587298123844) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 118209782210711) (lf 698139315229851656) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857240) (lf 891794094777827348) (lf 101717040857240) (lf 101717040857240)) (lf 15101305045) (lf 3539285)) (node (node (lf 855771350710796430) (lf 90170355744804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 15838576688) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274567) (lf 100065222246416)))) (node (node (node (node (lf 80273610948740) (lf 7084360455804573614104) (lf 80273610948740) (lf 80273610948740)) (node (lf 100067236438150) (lf 127553751547952) (lf 100067236438150) (lf 100067236438150)) (node (lf 127008023044231) (lf 13960265798) (lf 127008023044231) (lf 127008023044231)) (lf 131957033582820)) (node (node (lf 3020038157) (lf 123155906297886) (lf 3020038157) (lf 3020038157)) (node (lf 131404458746023) (lf 882780298319101960) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 891820483057057840) (lf 14430150867) (lf 14430150867)) (lf 16443662547)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 8707836057283482812428) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1044949476047650886) (lf 53332287348809) (lf 53332287348809)) (lf 3408159)) (node (node (lf 10330573028832560988180) (lf 882790748511567884) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 135249997512726) (lf 1466539) (lf 1466539)) (lf 1585320401457348696) (lf 3457393))) (node (node (node (lf 1105927) (lf 7084261378811794538524) (lf 1105927) (lf 1105927)) (node (lf 3288637449) (lf 130855843618926) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 130856380121176) (lf 57730333745161) (lf 57730333745161)) (lf 132507057873069)) (node (node (lf 25840603766799) (lf 100067101294636) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622097) (lf 9445615746041636225032) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530389) (lf 130855843250224) (lf 119311307530389) (lf 119311307530389)) (lf 13798700558169410289718)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 6125057700878335901710) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493337) (lf 1062977069367787624) (lf 123709622493337) (lf 123709622493337)) (lf 3359031)) (node (node (lf 7969822186296669536392) (lf 1107970730014720014) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548469) (lf 972891878788366358) (lf 1548469) (lf 1548469)) (lf 1153045214564909264) (lf 5829873768000938803216))) (node (node (node (lf 1122313) (lf 7822284264148849655836) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 5534689829625983565832) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 8560036937906308562980) (lf 128106595131529) (lf 128106595131529)) (lf 131957436268718)) (node (node (lf 783713206178758790) (lf 1409068) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 9445804897225986129928) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 7305793459875714990136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105473)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 6789077440436839301140) (lf 3825655833) (lf 3825655833)) (lf 1826971) (lf 3391821)) (node (node (lf 846763051944411276) (lf 11141341222) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 108862791794726) (lf 12819226783) (lf 12819226783)) (lf 16443580645) (lf 94567664025616))) (node (node (node (lf 900799099506311300) (lf 7895990176750040891422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 118756383326216) (lf 130303739076749) (lf 130303739076749)) (node (lf 182526178721804) (lf 828753594659766310) (lf 182526178721804) (lf 182526178721804)) (lf 141303419363565)) (node (node (lf 114358941237388) (lf 117659421818926) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322573477) (lf 127552744914956) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 8781541999571487998020) (lf 135804250415255) (lf 135804250415255)) (lf 3375377)) (node (node (lf 7896026205551489900690) (lf 85221278351368) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 936849887495389204) (lf 499763) (lf 499763)) (lf 14832803997) (lf 3359067)) (node (node (lf 8191210140077751713934) (lf 972867689868099620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 107764488110136) (lf 140750441906360) (lf 140750441906360)) (lf 16040927463) (lf 105562780467216)))) (node (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 114361558589496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 130855172161606) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 131957033566408)) (node (node (lf 95118293049483) (lf 7084333445201925619756) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 1044909887320358920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1062957271447273520) (lf 14430134419) (lf 14430134419)) (lf 16309182643)) (node (node (lf 117108525670547) (lf 1474612) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 91268994875406) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 8560262136579375169606) (lf 53332287332377) (lf 53332287332377)) (lf 3522847)) (node (node (lf 101715094462613) (lf 1098963530625744908) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 114359276011542) (lf 4362575925) (lf 4362575925)) (lf 1585337444088905816) (lf 3252619))) (node (node (node (lf 4764917767) (lf 7895981168451274506268) (lf 4764917767) (lf 4764917767)) (node (lf 7046733833) (lf 76974940848136) (lf 7046733833) (lf 7046733833)) (node (lf 110514274869385) (lf 130857453863016) (lf 110514274869385) (lf 110514274869385)) (lf 16175177901)) (node (node (lf 87420906365067) (lf 8855301941074556616748) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288702993) (lf 8707754990291166740488) (lf 3288702993) (lf 3288702993)) (node (lf 134705007239381) (lf 1071975465952673840) (lf 134705007239381) (lf 134705007239381)) (lf 135805928259766)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 8560036925811680657422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638552) (lf 8707908156658962727000) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3375425)) (node (node (lf 253979) (lf 747682760227078164) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 91270471270436) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 85771570872336))) (node (node (node (lf 4899086345) (lf 109961632350236) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 7969660047360073564168) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 972867685371478052) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946281)) (node (node (lf 26939175854089) (lf 100067235512366) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 7305550241306580729868) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 8560181064089500958776) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441)) (node (node (lf 100615582834823) (lf 131955757547606) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543129) (lf 101165002326036) (lf 4362543129) (lf 4362543129)) (lf 999920077649821850) (lf 3539277)) (node (node (lf 8117414155484147122316) (lf 1704091) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 130853024677926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676933) (lf 95667175669776))) (node (node (node (lf 1006739467) (lf 98966650126366) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674252) (lf 135249057988616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 183625824583694) (lf 1071947978161651750) (lf 183625824583694) (lf 183625824583694)) (lf 141303419363537)) (node (node (lf 10134659219) (lf 131953073193006) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 738667307924226060) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1044949475913433156) (lf 135804653068487) (lf 135804653068487)) (lf 3522833)) (node (node (lf 1253401) (lf 114359612276744) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 936857584076898324) (lf 516139) (lf 516139)) (lf 794719) (lf 3318163)) (node (node (lf 125906229502117) (lf 91269867372582) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 127555697705016) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 123154966773776))))) (node (node (node (node (node (lf 1161938600137375748) (lf 85772107743256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125355869642884) (lf 972868789379727398) (lf 125355869642884) (lf 125355869642884)) (node (lf 125358554259588) (lf 13960249412) (lf 125358554259588) (lf 125358554259588)) (lf 15503777959)) (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 8560027915313891016712) (lf 61026184060967) (lf 61026184060967)) (node (lf 131956429430984) (lf 8560181054193896308774) (lf 131956429430984) (lf 131956429430984)) (lf 1153054011731837160)) (node (node (lf 14161436819) (lf 7822284277342989189172) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 1044912086343614476) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 8707836088069808390212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 48929945346057) (lf 698139315498287116) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 101165136543766) (lf 1564861) (lf 1564861)) (lf 15101321431) (lf 3490145))) (node (node (node (lf 10000375941) (lf 116558433779736) (lf 10000375941) (lf 10000375941)) (node (lf 3825606695) (lf 972886381565771846) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 15839395948) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819)) (node (node (lf 6346382602072256233604) (lf 95669054717996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 8560117987306438590472) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 1044943972181000240) (lf 48933972254741) (lf 48933972254741)) (lf 134706483601589)) (node (node (lf 99516071190661) (lf 116560447045686) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 13959806990) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 9076843028238220197958) (lf 123709622509781) (lf 123709622509781)) (lf 3522861)) (node (node (lf 101715094446217) (lf 85221681004558) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 7305739397988488773654) (lf 4094009373) (lf 4094009373)) (lf 141302345474265) (lf 3416479))) (node (node (node (lf 10134610055) (lf 7084360458003596869660) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 78074452492296) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 135255903092846) (lf 119310502125705) (lf 119310502125705)) (lf 7584210991)) (node (node (lf 96217938911371) (lf 8855392013067104190508) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477585) (lf 1071971069651173384) (lf 4362477585) (lf 4362477585)) (node (lf 134705007206597) (lf 1099005860212703280) (lf 134705007206597) (lf 134705007206597)) (lf 17248919773)) (node (node (lf 30238650343447) (lf 1572928) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 936849887092736014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844770111514) (lf 9445795942803289505896) (lf 12765696389844770111514) (lf 12765696389844770111514)) (lf 3547567)) (node (node (lf 1269899) (lf 747682760361295894) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 118758262374436) (lf 4228309023) (lf 4228309023)) (lf 133056612319460) (lf 86871082516496))) (node (node (node (lf 110511187370119) (lf 117658213859356) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238057828838834188) (lf 90169080578056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769480) (lf 7305793448880598712356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 70926084202545)) (node (node (lf 1225005488064790536) (lf 105564793733166) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 93091568025198314593337364) (lf 90169349013516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 1098992670636671032) (lf 119311441748167) (lf 119311441748167)) (lf 3227907)) (node (node (lf 118209782145171) (lf 1966192) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 129752305074196) (lf 864792845495992472) (lf 864792845495992472)) (lf 761941) (lf 3539279)) (node (node (lf 10551960982613777399822) (lf 16510050422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664571351088) (lf 1703984) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 9003074085041038983332) (lf 98965710602256)))) (node (node (node (node (lf 1138823) (lf 94568200896536) (lf 1138823) (lf 1138823)) (node (lf 3691372583) (lf 108862053597232) (lf 3691372583) (lf 3691372583)) (node (lf 127008023060679) (lf 134153572876356) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404873)) (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 7969741112153366380552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080987069898621072) (lf 972878680487821360) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1153054011597586640)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 972891878117277708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 8781713136357328388164) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 48932092846101) (lf 747682759690207244) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 127553416003606) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3211625))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 1107994370387132486) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 17181573248) (lf 57730333745221) (lf 57730333745221)) (lf 1941613)) (node (node (lf 774704907278172292) (lf 98967589650476) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 8560172030501967134728) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632852) (lf 118761215164464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134705544077493)) (node (node (lf 117108525670533) (lf 1490998) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 130851414065166) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1044953874765250648) (lf 123709622509721) (lf 123709622509721)) (lf 3424565)) (node (node (lf 828746454143238280) (lf 972862741193359374) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 936856484699471894) (lf 1581245) (lf 1581245)) (lf 1013431976714764496) (lf 7822104113566684741648))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 7231763262812585050120) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 6789149506826970382372) (lf 114912455598217) (lf 114912455598217)) (lf 131957436268774)) (node (node (lf 783705509597364358) (lf 117659287601196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 8707908112678497615880) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1153051255569743920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753864720572)) (node (node (lf 84023517546404981246148614) (lf 131954818023496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 1153035863346642958) (lf 31339772813337) (lf 31339772813337)) (lf 1810587) (lf 3211591)) (node (node (lf 10478164998020038606860) (lf 1044920335768289302) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 140748495257636) (lf 12953575583) (lf 12953575583)) (lf 7315693637) (lf 8264916043329066860560))) (node (node (node (lf 110511187435657) (lf 7084324430306089467934) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 107761266884616) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315431437) (lf 9002902910864219226148) (lf 7315431437) (lf 7315431437)) (lf 70926084153393)) (node (node (lf 114908697043081) (lf 7896161322331974303790) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740181) (lf 107761535320076) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 7969885260326791331908) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 118209782145159) (lf 10402988040) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897432) (lf 1071938082557001748) (lf 105565532897432) (lf 105565532897432)) (lf 1843421) (lf 3178841)) (node (node (lf 999886538786652302) (lf 828752501791981604) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 15972810800) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274535) (lf 8265006115321614434320)))) (node (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (node (lf 126456052433063) (lf 130852286480432) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200129735) (lf 118760544075846) (lf 126458200129735) (lf 126458200129735)) (lf 1080992019110461640)) (node (node (lf 3020136461) (lf 131951999451166) (lf 3020136461) (lf 3020136461)) (node (lf 131403384938639) (lf 891787497708060680) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 114362363183152) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 81373390077966) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1062963874557165638) (lf 53332287348761) (lf 53332287348761)) (lf 3440927)) (node (node (lf 10330573028832560988168) (lf 114359612309516) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 747680004737122326) (lf 1466523) (lf 1466523)) (lf 12987084341976450695256) (lf 3482023))) (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (node (lf 7046832165) (lf 1044953871208480856) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614661) (lf 135254426697816) (lf 114912455614661) (lf 114912455614661)) (lf 15906726061)) (node (node (lf 2080514063) (lf 7379562415175108132908) (lf 2080514063) (lf 2080514063)) (node (lf 62126769446959) (lf 936857583271591944) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319301) (lf 140751448047664) (lf 134704470319301) (lf 134704470319301)) (lf 135805995245751)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 738668407435853838) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307448473) (lf 1071984268622545000) (lf 119311307448473) (lf 119311307448473)) (lf 3424567)) (node (node (lf 972878684850667656) (lf 1152999578523361294) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 1044949472826425366) (lf 12684992669) (lf 12684992669)) (lf 1153045214430691536) (lf 6420169578360718196752))) (node (node (node (lf 13745036271621) (lf 8855301932278463594524) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055082509) (lf 81372987424776) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 8781397866791225835556) (lf 128107668971721) (lf 128107668971721)) (lf 131957436235950)) (node (node (lf 1187857) (lf 98967723868206) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 5534662810227242549260) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 936856486981173304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 70926084087873)) (node (node (lf 87421443301511) (lf 131955623329876) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 936831195797438484) (lf 4362543157) (lf 4362543157)) (lf 1728715) (lf 3440973)) (node (node (lf 990878240020267148) (lf 1269808) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 13960003622) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638241477) (lf 7084333429808762830864))) (node (node (node (lf 900803497552822404) (lf 8855220868584682405918) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846771849111306380) (lf 127552476479496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449665551) (lf 114360349753382) (lf 7449665551) (lf 7449665551)) (lf 132507192107217)) (node (node (lf 114358941237384) (lf 117659421818926) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322573461) (lf 129751768203276) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 9002902928456405270596) (lf 135804116164807) (lf 135804116164807)) (lf 3408145)) (node (node (lf 7896026202252887867526) (lf 828747552714588168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 7969822183543728963604) (lf 499755) (lf 499755)) (lf 1810589) (lf 3391835)) (node (node (lf 1351717) (lf 1044925283906158628) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 108863999754296) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 116557896908816)))) (node (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 1071957876786708536) (lf 3288653861) (lf 3288653861)) (node (lf 126458200121478) (lf 135253218738246) (lf 126458200121478) (lf 126458200121478)) (lf 7449976939)) (node (node (lf 86321394720901) (lf 7895990184446622285868) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 1071931485487235080) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 1071964470836232240) (lf 16309182611) (lf 16309182611)) (lf 1108019665060905138)) (node (node (lf 117110136283283) (lf 7379562420672666271798) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 9529851918) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 8707836089169320017990) (lf 48933972287513) (lf 48933972287513)) (lf 3391789)) (node (node (lf 119307280507029) (lf 698140415144149006) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575917) (lf 972859988790083606) (lf 4362575917) (lf 4362575917)) (lf 123710025179345) (lf 3309943))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 3825606665) (lf 7231754255613330292744) (lf 3825606665) (lf 3825606665)) (node (lf 119311039013063) (lf 134155988795496) (lf 119311039013063) (lf 119311039013063)) (lf 15906676909)) (node (node (lf 96216999387275) (lf 105564659515436) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703085) (lf 8781541966586139164680) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237781) (lf 1108004263508508720) (lf 121510599237781) (lf 121510599237781)) (lf 135805928128694)) (node (node (lf 7822230220957885309060) (lf 123158187999296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 114358739140622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 977398781112287384) (lf 9076843038133824847960) (lf 977398781112287384) (lf 977398781112287384)) (lf 3408193)) (node (node (lf 221195) (lf 85222083657748) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 11006246948) (lf 4362592311) (lf 4362592311)) (lf 1990885) (lf 85771570872336))) (node (node (node (lf 4899151881) (lf 8855392004271011168284) (lf 4899151881) (lf 4899151881)) (node (lf 90671650296583557193433100) (lf 82472499068936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262142083443769540) (lf 1044925280483147812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 70926084202605)) (node (node (lf 26939175837705) (lf 100067235512366) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 7969633027961332547596) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 9076689898154307928120) (lf 65426915254295) (lf 65426915254295)) (lf 141303419248833)) (node (node (lf 118207768879239) (lf 131955757547606) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 107762072190996) (lf 106115288719541) (lf 106115288719541)) (lf 1810525) (lf 3359055)) (node (node (lf 1302559) (lf 15570526312) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 135251071254566) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15906676901) (lf 95667175669776))) (node (node (node (lf 9813857012692421804043) (lf 98966650126366) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 8707709974640019669132) (lf 140746616209416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 1107976775717486630) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347177)) (node (node (lf 12013707411) (lf 131953073193006) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 7969732107153134878732) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1062963874422947908) (lf 135804116066455) (lf 135804116066455)) (lf 3326231)) (node (node (lf 13745439023113) (lf 972862740790706184) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007679) (lf 972891878654148628) (lf 1007679) (lf 1007679)) (lf 6510338079) (lf 3375457)) (node (node (lf 125905692565637) (lf 828753601303609382) (lf 125905692565637) (lf 125905692565637)) (node (lf 125358554284229) (lf 129754720993336) (lf 125358554284229) (lf 125358554284229)) (lf 16040911047) (lf 131951059927056))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (node (lf 125356406513796) (lf 1044926383417786406) (lf 125356406513796) (lf 125356406513796)) (node (lf 1630279) (lf 118760409858116) (lf 1630279) (lf 1630279)) (lf 1908841)) (node (node (lf 13624270987) (lf 105563719991326) (lf 13624270987) (lf 13624270987)) (node (lf 61027123601455) (lf 9445471630853560107016) (lf 61027123601455) (lf 61027123601455)) (node (lf 123159329702032) (lf 1044949473900167206) (lf 123159329702032) (lf 123159329702032)) (lf 1085498367919587536)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 936849886958518284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 8707908145663846449220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773)) (node (node (lf 48932092846103) (lf 10403020812) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548467) (lf 108861718052886) (lf 1548467) (lf 1548467)) (lf 15101321375) (lf 3514795))) (node (node (node (lf 11074117765) (lf 8855401009271242670104) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 1044943975603830854) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 15973613678) (lf 57730333745223) (lf 57730333745223)) (lf 16040943787)) (node (node (lf 702640716170477700) (lf 7822230229749414133804) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 7305793433487435923464) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 1071965570347876400) (lf 64327403610133) (lf 64327403610133)) (lf 16443547861)) (node (node (lf 117108257235077) (lf 117659958689846) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 118756785979406) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 9445777909713082318918) (lf 119311441764553) (lf 119311441764553)) (lf 3506479)) (node (node (lf 119307280490633) (lf 828747553117241358) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 936849887629606934) (lf 12953559221) (lf 12953559221)) (lf 141302345474257) (lf 3383707))) (node (node (node (lf 11208351879) (lf 7896017197248293535772) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 6051171642093026263048) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 140753461313646) (lf 128106595147913) (lf 128106595147913)) (lf 13503521126143666995246)) (node (node (lf 96217938911367) (lf 116559775957036) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834161) (lf 1153035862943989768) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 1108013059601662000) (lf 121510330671253) (lf 121510330671253)) (lf 17248919741)) (node (node (lf 47830836387863) (lf 7896161336625625464904) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 936857583674245134) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 9445804950002544263272) (lf 1827037) (lf 1827037)) (lf 3195205)) (node (node (lf 1286173) (lf 85222217875478) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 127554355527716) (lf 4228243487) (lf 4228243487)) (lf 1876069) (lf 6420241635954756255760))) (node (node (node (lf 84122371432581) (lf 131951865233436) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 91268592222216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443753096) (lf 8560172045895129923620) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 70926084186217)) (node (node (lf 79724190736521) (lf 105564793733166) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025196665124454420) (lf 91268860657676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415315) (lf 1107999869891428408) (lf 135804250415315) (lf 135804250415315)) (lf 3482023)) (node (node (lf 100615985488007) (lf 698134917183275016) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 134150351650836) (lf 105565532897460) (lf 105565532897460)) (lf 6241820701) (lf 3391829)) (node (node (lf 86441664369572064459407374) (lf 17181139072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 14496235568) (lf 141300197744825) (lf 141300197744825)) (lf 7449944167) (lf 7084369458605781860368)))) (node (node (node (node (lf 1204359) (lf 94568200896536) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 13959913520) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 135253084520516) (lf 118210990497927) (lf 118210990497927)) (lf 132506789388489)) (node (node (lf 24740957921293) (lf 117658348077086) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 8560036922513145774088) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1044936275599491120) (lf 1728595) (lf 1728595)) (lf 7986913395)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1062963870664851468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 9445804930211334963268) (lf 48934106603593) (lf 48934106603593)) (lf 3522845)) (node (node (lf 48932092846089) (lf 85221546786828) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564843) (lf 129752439291926) (lf 1564843) (lf 1564843)) (lf 70925010329689) (lf 3244399))) (node (node (node (lf 13221798021) (lf 1245208) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 118761215713368) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 127557845188696) (lf 48933166948361) (lf 48933166948361)) (lf 7584194605)) (node (node (lf 774704907479523460) (lf 98967589650476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719377) (lf 8707745983091911983112) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 127557308317744) (lf 119311307530437) (lf 119311307530437)) (lf 1103514964915290292)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 135249460641806) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441666201) (lf 1071975472529522776) (lf 119311441666201) (lf 119311441666201)) (lf 3473717)) (node (node (lf 972861642219094152) (lf 1044920335231418382) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 936857584211116054) (lf 12685058221) (lf 12685058221)) (lf 1153045214564942040) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 7969633025762309292040) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 7305658340891777351716) (lf 128107668906181) (lf 128107668906181)) (lf 1080995317913796782)) (node (node (lf 783713206245908618) (lf 131952938975276) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282405043) (lf 8781695088973470040072) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 1153052355081388080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753327849660)) (node (node (lf 87421443301523) (lf 1638472) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543159) (lf 9445804900524521013262) (lf 4362543159) (lf 4362543159)) (lf 1827027) (lf 3293511)) (node (node (lf 85837127663780156267462668) (lf 1071941933532561430) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 11140464678) (lf 12819292335) (lf 12819292335)) (lf 7852564549) (lf 8855211853688846254096))) (node (node (node (lf 684626317392527492) (lf 94568603549726) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460010125) (lf 108860778528776) (lf 103915460010125) (lf 103915460010125)) (node (lf 182525104783372) (lf 8560262117887677497380) (lf 182525104783372) (lf 182525104783372)) (lf 13577380161132323242032)) (node (node (lf 79724123619464) (lf 116559910174766) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 13959790604) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 8560181070686570725444) (lf 135804250415303) (lf 135804250415303)) (lf 3326217)) (node (node (lf 6715326495144419672198) (lf 738675560167014408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532881048) (lf 7231952420594004721684) (lf 105565532881048) (lf 105565532881048)) (lf 15101304989) (lf 3211609)) (node (node (lf 999903581552459926) (lf 882795697320525860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 16509747248) (lf 140750441922748) (lf 140750441922748)) (lf 7986864231) (lf 8855301925681393827856)))) (node (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504774) (lf 882806692436803640) (lf 126455515504774) (lf 126455515504774)) (node (lf 117661167575174) (lf 127556637229126) (lf 117661167575174) (lf 117661167575174)) (lf 128108541542600)) (node (node (lf 86321394720907) (lf 131951999451166) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458745999) (lf 114358336487432) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 972885277557686320) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 117108257235091) (lf 131953475846196) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 936831195394785294) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 1071971073811923014) (lf 48934106505241) (lf 48934106505241)) (lf 3473695)) (node (node (lf 10330573028832560971784) (lf 1044920335097200652) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1400987) (lf 936839992024809494) (lf 1400987) (lf 1400987)) (lf 1585337444088922204) (lf 3539313))) (node (node (node (lf 4764803079) (lf 86871887822876) (lf 4764803079) (lf 4764803079)) (node (lf 3825508361) (lf 1071984265065775208) (lf 3825508361) (lf 3825508361)) (node (lf 119310502125765) (lf 140751984918616) (lf 119310502125765) (lf 119310502125765)) (lf 16175177957)) (node (node (lf 3154255887) (lf 7896071249239915102252) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 7969885227341442498568) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 1044953867785797680) (lf 117112149942421) (lf 117112149942421)) (lf 135805189939383)) (node (node (lf 7822230220957885309074) (lf 8855401031261475225664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 9445471634152094990350) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622395033) (lf 1153049061915361384) (lf 123709622395033) (lf 123709622395033)) (lf 3359035)) (node (node (lf 972878684850651272) (lf 10403086356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548461) (lf 8560262110191096102934) (lf 1548461) (lf 1548461)) (lf 1594336947366314084) (lf 6641530507245635469328))) (node (node (node (lf 1677860873) (lf 105563585773596) (lf 1677860873) (lf 1677860873)) (node (lf 59926672416805) (lf 6789068426640514777096) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 9445480653445977653284) (lf 119311039013001) (lf 119311039013001)) (lf 131407344877742)) (node (node (lf 9346855575561) (lf 98967723868206) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 78074720927756) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 936857586492817464) (lf 1761367) (lf 1761367)) (lf 17248952545)) (node (node (lf 100615985504407) (lf 131955623329876) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 7969669061156398088212) (lf 35737953542169) (lf 35737953542169)) (lf 1728667) (lf 3457357)) (node (node (lf 990895282651873428) (lf 12349300792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 118758396592166) (lf 1581121) (lf 1581121)) (lf 15638241445) (lf 8264925050528321617936))) (node (node (node (lf 900803498022609030) (lf 95668115193886) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763674276) (lf 129751499767816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 183625824583750) (lf 1044926379994775590) (lf 183625824583750) (lf 183625824583750)) (lf 141303419363561)) (node (node (lf 114358941221000) (lf 123156980039726) (lf 114358941221000) (lf 114358941221000)) (node (lf 103916265447589) (lf 135249326424076) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 9445624786226239815748) (lf 118211661586583) (lf 118211661586583)) (lf 3457297)) (node (node (lf 7896026205551489900678) (lf 882790748243132424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1007677) (lf 8560117993903508357140) (lf 1007677) (lf 1007677)) (lf 1826911) (lf 3473755)) (node (node (lf 3557138469) (lf 1062939682415673380) (lf 3557138469) (lf 3557138469)) (node (lf 5704851525) (lf 13960151096) (lf 5704851525) (lf 5704851525)) (lf 15638257863) (lf 117657408552976)))) (node (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 10000343173) (lf 10000343173)) (node (lf 3825524773) (lf 114362363895876) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 140750776959046) (lf 1646665) (lf 1646665)) (lf 16040960235)) (node (node (lf 95117487743109) (lf 8264925065921484406828) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 1152996279987863560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771796639890) (lf 1153029265336860720) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2007157)) (node (node (lf 86321931657349) (lf 7822284278442500816950) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 101164599672846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 8707908146763358076998) (lf 53332287234073) (lf 53332287234073)) (lf 3440941)) (node (node (lf 101715094462601) (lf 10403037198) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 1071939182068629526) (lf 4362575901) (lf 4362575901)) (lf 141302345490649) (lf 3449251))) (node (node (node (lf 10134560903) (lf 94568469331996) (lf 10134560903) (lf 10134560903)) (node (lf 7046897713) (lf 7305541231908302716936) (lf 7046897713) (lf 7046897713)) (node (lf 128107132035271) (lf 135255500439656) (lf 128107132035271) (lf 128107132035271)) (lf 1080994218402152620)) (node (node (lf 87420906365063) (lf 105564659515436) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 9445624753240890982408) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771141) (lf 1153040260453302320) (lf 134704738771141) (lf 134704738771141)) (lf 135805122822326)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1044913185855242254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627771322520) (lf 9445777919608686968920) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3473729)) (node (node (lf 1286299) (lf 1044920335634071572) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 101166076067876) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 6346391609265000529936))) (node (node (node (lf 79791760533807327459983364) (lf 116558702215196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651620) (lf 6789077433839769534472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7969930299079227113608) (lf 1153011673150652452) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856946225)) (node (node (lf 1224988445433233416) (lf 7896071250339426730030) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 81373255860236) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003847) (lf 1044949475108126776) (lf 65426781003847) (lf 65426781003847)) (lf 141303352131776)) (node (node (lf 118209782161559) (lf 1753174) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 13959856148) (lf 101717107974297) (lf 101717107974297)) (lf 6510321749) (lf 3408207)) (node (node (lf 10551816850382935736334) (lf 15838961772) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601592) (lf 12348489776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16443547845) (lf 7822230214356251344912))) (node (node (node (lf 9597722763) (lf 100066161770526) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 6125057697579801018376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085524113) (lf 1153012772662280230) (lf 123709085524113) (lf 123709085524113)) (lf 132507057856721)) (node (node (lf 14161191059) (lf 1425454) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 8560027917512914272268) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1071971073677705284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 31337759301653) (lf 1044920334828765192) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 1044949472692207636) (lf 417835) (lf 417835)) (lf 778327) (lf 3408225)) (node (node (lf 125906229436549) (lf 882796796832153638) (lf 125906229436549) (lf 125906229436549)) (node (lf 116561655931012) (lf 135252279214136) (lf 116561655931012) (lf 116561655931012)) (lf 16040911015) (lf 131951059927056))))) (node (node (node (node (node (lf 1138821) (lf 86871619387416) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 1071947981182058534) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5839069255) (lf 127556503011396) (lf 5839069255) (lf 5839069255)) (lf 7584161865)) (node (node (lf 13624500363) (lf 109961766567966) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 6789149491433807593480) (lf 61026184060943) (lf 61026184060943)) (node (lf 131955422724240) (lf 8560262118987189125158) (lf 131955422724240) (lf 131955422724240)) (lf 1153054011731837136)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 8560117989505461846028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 8781695121958818873412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 31337759285257) (lf 9396248588) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 13959872534) (lf 1548459) (lf 1548459)) (lf 14967038111) (lf 3539297))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 1071965573368102982) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 16376266868) (lf 48933166964745) (lf 48933166964745)) (lf 15772246187)) (node (node (lf 774698310208405636) (lf 7896017206044386557996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365777) (lf 936856483759947784) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 1107994367903711280) (lf 64327135043605) (lf 64327135043605)) (lf 16443547829)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091735) (lf 127552879132686) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764505) (lf 8781713137456840015942) (lf 119311441764505) (lf 119311441764505)) (lf 3522863)) (node (node (lf 119309428007061) (lf 891797947900542990) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 7969822184643240591382) (lf 12953559213) (lf 12953559213)) (lf 141302345441489) (lf 5756068777307456864272))) (node (node (node (lf 13355835527) (lf 98966515908636) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 6124958618387998687240) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 135256305746036) (lf 119311039013061) (lf 119311039013061)) (lf 132507192090799)) (node (node (lf 6420178585566483398790) (lf 116559775957036) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 8560262102494514708488) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 1153049056546455600) (lf 134704470204565) (lf 134704470204565)) (lf 140753864851676)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 972891878251495438) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 9445804952201567518828) (lf 1810643) (lf 1810643)) (lf 3342661)) (node (node (lf 10478164980977407000588) (lf 891797948437413910) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 129753378816036) (lf 12953575607) (lf 12953575607)) (lf 7852597349) (lf 7084324422609508073488))) (node (node (node (lf 110510650499205) (lf 131951865233436) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 9127198728) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 7969885242734605287460) (lf 15772246155) (lf 15772246155)) (lf 62129722695729)) (node (node (lf 114908697059469) (lf 109962840309806) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593222676) (lf 9395634188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 9076770962947600744504) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 118208171532423) (lf 698136016694919176) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 135249863294996) (lf 864792845495992472) (lf 864792845495992472)) (lf 761885) (lf 3424597)) (node (node (lf 105014031999119) (lf 747687708499165220) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 15570108464) (lf 106115624304824) (lf 106115624304824)) (lf 7986815079) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 95667712540696) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 118757658394672) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 140750642741316) (lf 127007083520135) (lf 127007083520135)) (lf 1080992019110461640)) (node (node (lf 1946296333) (lf 123155906297886) (lf 1946296333) (lf 1946296333)) (node (lf 105015105872015) (lf 9445480638052814864392) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1107986671322202160) (lf 5839167571) (lf 5839167571)) (lf 16577896691)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 1107999866938638348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 972891882009591878) (lf 48934106603545) (lf 48934106603545)) (lf 3359007)) (node (node (lf 10330428896601853558792) (lf 828747552983023628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564827) (lf 130851950936086) (lf 1564827) (lf 1564827)) (lf 12987084341976450695256) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 6346391615862070296604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 127557308735592) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 129756868477016) (lf 57729259970569) (lf 57729259970569)) (lf 16175177963)) (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 8781532959386884407304) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771155) (lf 129756331606064) (lf 134704738771155) (lf 134704738771155)) (lf 1684411689229664342)) (node (node (lf 117110136283269) (lf 8855392024062220468288) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 140747018862606) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 1153040265822339160) (lf 123709622493385) (lf 123709622493385)) (lf 3506485)) (node (node (lf 972878684850667668) (lf 1071934784895041550) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 8560181045397803286550) (lf 12685058205) (lf 12685058205)) (lf 1153045214564942032) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 7379562406379015110684) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 8559928836122088685576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502109321) (lf 7969741127546529169444) (lf 119310502109321) (lf 119310502109321)) (lf 1080995317913796782)) (node (node (lf 783713206245908614) (lf 131952938975276) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12148170899) (lf 9445777875628221857800) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1153056753127964720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134156258083004)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 82473304375316) (lf 35737953558553) (lf 35737953558553)) (lf 1827019) (lf 3375437)) (node (node (lf 103914386137229) (lf 11007123492) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 101166210285606) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 94567664025616))) (node (node (node (lf 7379382255801213173892) (lf 94568603549726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884133) (lf 13959757832) (lf 130304812884133) (lf 130304812884133)) (node (lf 182526178525196) (lf 8707836070477622345764) (lf 182526178525196) (lf 182526178525196)) (lf 132507192107241)) (node (node (lf 936828446616682632) (lf 116559910174766) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 118756651761676) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 8707755023276515573828) (lf 119311441649815) (lf 119311441649815)) (lf 3391755)) (node (node (lf 7895918115861830975622) (lf 747682759421771784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 7305739396888977145876) (lf 516157) (lf 516157)) (lf 1810645) (lf 3342681)) (node (node (lf 999903581552459918) (lf 891802896575283236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 17180917808) (lf 140750441922744) (lf 140750441922744)) (lf 7449927751) (lf 105562780467216)))) (node (node (node (node (lf 1409392645) (lf 7822284261949826400280) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375686) (lf 891813891691561016) (lf 126456052375686) (lf 126456052375686)) (node (lf 126457260597382) (lf 129755660517446) (lf 126457260597382) (lf 126457260597382)) (lf 131957033582792)) (node (node (lf 95117487743115) (lf 1294366) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780147877691534) (lf 972852292208689160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1044942872669356080) (lf 16309215443) (lf 16309215443)) (lf 16577880243)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 9445408583757311688718) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1153035867104739398) (lf 53332287332425) (lf 53332287332425)) (lf 3490079)) (node (node (lf 84122774184073) (lf 1062934733606715404) (lf 84122774184073) (lf 84122774184073)) (node (lf 855787295240175770) (lf 828744798566744086) (lf 855787295240175770) (lf 855787295240175770)) (lf 1585337444088922200) (lf 3211639))) (node (node (node (lf 2617434119) (lf 6420241642551826022428) (lf 2617434119) (lf 2617434119)) (node (lf 7046897701) (lf 5460866824533992112136) (lf 7046897701) (lf 7046897701)) (node (lf 128106595147973) (lf 129757942218856) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823917)) (node (node (lf 3154370575) (lf 8265006130714777223212) (lf 3154370575) (lf 3154370575)) (node (lf 4362477613) (lf 8560181037701221892104) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319253) (lf 1062968266563715120) (lf 134704470319253) (lf 134704470319253)) (lf 135805928259798)) (node (node (lf 7822230218758660702340) (lf 117660629778496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 747675606690611214) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 1071986467645800556) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3350935)) (node (node (lf 237595) (lf 738675560972320788) (lf 237595) (lf 237595)) (node (lf 1548445) (lf 9076843001849941131286) (lf 1548445) (lf 1548445)) (lf 1892581) (lf 7822122127965194256400))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 936830095480487944) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 828752495148138532) (lf 128107132035209) (lf 128107132035209)) (lf 1974385)) (node (node (lf 26939175854093) (lf 7896026214343152943150) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 639588116121894924) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254343) (lf 7969885253729721565240) (lf 65426915254343) (lf 65426915254343)) (lf 17248952513)) (node (node (lf 118208171548823) (lf 1736788) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 9932505108) (lf 3825639449) (lf 3825639449)) (lf 1663131) (lf 3490125)) (node (node (lf 990895282651873420) (lf 13154607172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862534705) (lf 127554489745446) (lf 70922862534705) (lf 70922862534705)) (lf 16443613413) (lf 8855220860888101011472))) (node (node (node (lf 900803498022609028) (lf 95668115193886) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062944631225090188) (lf 130851011411976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 183624750645262) (lf 1062940778772693030) (lf 183624750645262) (lf 183624750645262)) (lf 132507192074449)) (node (node (lf 1543675923) (lf 123156980039726) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 140746884644876) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 972891881875374148) (lf 135804116164759) (lf 135804116164759)) (lf 3490065)) (node (node (lf 7896026205551422750854) (lf 891797947497889800) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 936856484565254164) (lf 516147) (lf 516147)) (lf 6510338135) (lf 3539291)) (node (node (lf 99517413499013) (lf 1107975678689460260) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266820) (lf 118759604551736) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638257831) (lf 123154966773776)))) (node (node (node (node (lf 11074084997) (lf 7896161310237346398232) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 1044942876092203076) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 14497218648) (lf 48933166964805) (lf 48933166964805)) (lf 15906726091)) (node (node (lf 95118293082253) (lf 8855220876281263800364) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 936849886690082824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 114362497417264) (lf 48933972369477) (lf 48933972369477)) (lf 16443662549)) (node (node (lf 99516339658901) (lf 105565330604086) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 107761669537806) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691760790363645214744) (lf 8781695123058330501190) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457325)) (node (node (lf 119307280507017) (lf 9530466318) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 1107967979624464406) (lf 4094074925) (lf 4094074925)) (lf 141302345490641) (lf 3187075))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 7046832137) (lf 7969624018563054534664) (lf 7046832137) (lf 7046832137)) (node (lf 114912455614601) (lf 140753058660456) (lf 114912455614601) (lf 114912455614601)) (lf 1957999)) (node (node (lf 96216999387271) (lf 7896107278036934131756) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446957) (lf 972891877848842248) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1062977062656868400) (lf 119311307415701) (lf 119311307415701)) (lf 17248985325)) (node (node (lf 17044108140563) (lf 131954281152576) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 1071934784022118414) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 9445804941206451241048) (lf 778333) (lf 778333)) (lf 3506497)) (node (node (lf 1302683) (lf 10403102742) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 108862657576996) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 7084261372214724771856))) (node (node (node (lf 84122371432583) (lf 116558702215196) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421184014633310388236) (lf 936831194992132104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560226109437932765320) (lf 7305739405685070168100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 70926084202601)) (node (node (lf 1225005488064806924) (lf 8265006131814288850990) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64324987297813) (lf 6789068428839538032652) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1062963873617641528) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 100615985488019) (lf 131956428636256) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 118757188632596) (lf 106115288719513) (lf 106115288719513)) (lf 794717) (lf 3457359)) (node (node (lf 10551960965571011592206) (lf 15973179502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601584) (lf 13153894448) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16443547813) (lf 8264952072126085890064))) (node (node (node (lf 11476770955) (lf 100066161770526) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 6789140484234552836104) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 8560118003799113007142) (lf 132505178546321) (lf 132505178546321)) (lf 141303419347153)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 114358604922892) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 1153035866970521668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424537)) (node (node (lf 48929945346069) (lf 1071941932593037320) (lf 48929945346069) (lf 48929945346069)) (node (lf 1007659) (lf 1098992668220751892) (lf 1007659) (lf 1007659)) (lf 6376054815) (lf 3440993)) (node (node (lf 98967590576260) (lf 891803996086911014) (lf 98967590576260) (lf 98967590576260)) (node (lf 125357748953220) (lf 140749837434936) (lf 125357748953220) (lf 125357748953220)) (lf 16577781959) (lf 1179664))))))
set_option maxRecDepth 524288 in
private def p28685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39fe3008e7e9cf3068c73c4e8989f23a22731c04b1cc53a8e25885589d43012c27d84188f33010420b478d8f321e3274fc00f01a13a060d28e79803a01ca39ac5d3097e39e21c0c7a50e6a0e023cfc5f51d011dae34786b68e93069400e806e8a3f1d243cf876b0a3d3a762fa8445082d3a6e0cb80728edf130429e44d3803a01b2267c4cf0a8e134a37dc6fb0e6e1dba74cc57103a53a5e2f986109d2b0e4414b4e938c223a462e1824d0c8e0a72747c387052d3a3601383fe9d170cbc0b842f785fa0db2175c2f705d60e5a731c5f50882398a740c5d31d013a2627985589d0f1a4c1cb433186620cd41cb479b8c86258a3bcc7790f353a162e986149d07187431e4e81886e183a73fc32d042d37760cc8ddc8c9f19bc2f8864e9cfb19bc6dd4e7b811603d2388c6f70e2114161268396802b00542824e79805639e2377c5f71bc901ee377807a9cf3113420046b189c21a343584e77897e04ca73ac4c105fa04da326c5c10c9939ce2e0865489d713ac27385588a0b173425083f68a07140c2a685049b7301346dc4e718a4e39be24885009cdb128c1fb4e6b8bba12f47094e69833e399e01e8072868317fc0208418867f0cfc1c583409ccb174430a4e6389de1062730c009000a05b272fc00502dd397622c8074861f011c20b430b861e0e141854e5b8ad2366e2c185aa8f4301346cd479782ae161c2804789824215c426646af89da104a2dac5b50d5e1e243d087969cb3006c036800b014d05d60ba8b5903122fda0bac187031a2d7a0b8c175001a05c272bc3531ca1395672a8e57178a08d45fc4e57847209045de4e5594e629a411b8a629ca700940ff4e5190260d644824e4f9c9e2d7c5fb817d1711393e7278b59030a2d3a727c18b02fe2e0a726c0f90261392e2b4852f0b5539262d684550b5d391e2b5847b1c8b1b542d7471f8f261c7a721c1d301f235b2391c7430e45390625a8558865301f405141ef87120e0c2c281ee86470ca419183969c7f0f3419c4e3d81f205ba71dc0b50c862d2271cc0f9026d1af603e80a68d771aec2df86bc9c6f32bc6588659195935d60df8d750ab138c608c8e308433180410c4e35879236ba2d9c569080516c62d985450b611cce3ce87329c6717742018571098e0f8a718c57107c538be19784fe83af06f40eb4e2d8b0a16aa715c07d014938a60e181bd0149389e03e80c89c4b091c0084e2387920f9a710c2cd072d387e01581329c3b0404273849c9c3717f470cc03f0429385e006800f0191385612282968ecf1e743b34e13889e384601084009c1f17c43084e0d877a0f6a705ce0b1c1a2f5c10d8bc49c1b08cc1138bb89c172eec5f382211799382601e806e9c0f17c43074e058bfa170a701c6910ab1380657680d7164537fe35486ca9bfb03e40994dfb83da0f440674df98abe11b2056c1570b0e07c2054c0a9000e02b26b4c3cf1ad137de0dc83c3028607826fac1b9078a02dc0f14df38d4a1a7c2e14df18b2a0f7c6f7c7830f0a1cfa0f6c1bf03d904ee36586cd0d1e175c2e14135826a002409d43f1803e0fbe2ef82fb040901de1f8838307dd01d603b800500e91b8601583fc8dbf000c37086de9bdb188c2344deb8102029a6f4c04b1bd11bfe3ce86fe9bd313ec6d54de78ba60fea6f2c32b042d130e25984c30ab1378e2e886109bc30b541cb4ddf801e05ba6eec0f902e5376e01680109bb317641fd4dd7886e372a6eac5d90805374e12282729ba3178401683fe9b9f13bc21d84149b9b10f46e5c5f5082d2076251881c9b9303ec1cb4dc780520c0c09b4089838602226e2c0850191370e2fd87198c060a62374c7190b2a1ba43c34dc1842e17dc30184609b67003c0bb470f9b661c3a6dfc6e50e2936f6007816c9b7718743254db98c06105a6dbc601042d355e2b68d569b6b0ecc0ea475b8eb636ce3d2877a9b6304ac08c8010824b045409280109b5f091414e41d58ae207526d6c34507d136ae2ff841a9b53180c20d4da78c0608626d2c3a907d9368e1d583ec9b3306f46cc4da18f4a1d6a6cfc56b1b3b0ec436647458f421d126cdc603042d1d7e37b877c8dcb1b943af471b8f461c6a6c8c1bd1b2136661d481d69b2f0e9c6bd4d958a3e1d143d0876c9b2315cc6c8478b8e8a1e843c54d93837e070c0644d91876e075a6c7cc370cba30e26c6c2450531362e2f9860e8c3316dc35c46178c2e16dc30c4d898b7e17043254d878b6e16e43254d858bf21ae23c8c6e50f21360e1d383e69b030d846ad4d7f868635f61c882a09af7091413c4d79807601c400380c89aef010c06447058e761bde3d187048dcf1b9c37b4d75820207b2394c7a30e5135ce1668d71848a0eb41cb4d6f875e047c1f14d6d83ae074c1d781369ad7049c0da4d69837e05540f646538ba2183a328c5dd0801033e32885bd0ca50336066800b019d1d0637487408e4f1ba43934d6781f200426b2c1bf03dd358e24884cc9ac306e416483bf07be078c6afc7391abb1e9438747178f0a1c5a6adc3a507cd35661d682749aaf0ecc0eb470b8dce1c2a6aac1b7011a072c6a9c0df0e0a1e8c3794d518126023c3e74d4f8af216526a6c5c10b720edc2b983e303aa1b3c08f86ac83ab06f409081d487c706f40ea43e187c60dbc1f04d4b836e15841ce81c88b3306e42bd83bf03c1165e2cc853f0b2d352631483950ab1) (ReplayFast.packedGroup 6 0x1cac38e50078a7640162c185aea007083471f50018c6e3ffe31885c29ffb019407a4f15878e3c527f3c3b51fcd3fee04e809700213fe62ec84009fef15ac3654ff58ada355c1f180230132044400847338e661c4a7f3c56b1fcd3fce2ee83fe9fe317f41094fef8ada0f8a7f6c04505393f861d98fe09fd712540824fe9841a02fc14b47698e1a1da27f3c6d51f953f9636a8fe3890216c27f0c56d1f353f7e1398fdd8bb608127edc3a71f713f6624884fe9faf027c6c84fd58902258a7e9c5830a5616b27e8c12706113f3e02280109f9b121c2d84fcb8c721b326dfcdbf08f13f262c28d689f8f0eac7dc4fb187a23ec27e2c5ff08253f0e70186ac9f8304240e44fbf8b7a183a7dec30d072209d27ddc12d07c53ee61e483ec895f12bc2ac4fb78ada3bba7dac54d09910e0616583809f57160c7d54fb3873e158c049810f03993ec60608e429f5f14c47d6c5690b593eae29185ac9f5317dc10947278e4e1d8a7d3c7550e113e962ff87989f47177c1004fa188d215627cfc6d900ed3e7636c83ec9f37027c0eb46fd8dee1bf27cac6d91f293e6626684c91f2f00ac76b4f7980523de26adc3c706b6356a7cac3c71b453e4e01481fe9f2317541004f8f8ada075a7c6c04b08293e2e1e3835f07d53e2604880b1054e3e1e0f18f8581be3e0e37a87149f03065c71e4f7f8baa3df600f82029dbb111476e4ea381f2066c0118ea29acf010c6b34ead8d5a0b347564f7b81f60b5a6e3c4c11b8d3a7e0218e9f02ed3de607e81309eef011c70d4ef5804a03d23b9c4a71de91b963728772852701141494f7580463acc09c4f738b821ab2736c3a907cd004e009842d1cd93dc601282029ea717847a94f4d80523d327b7c5871ac93db600282049ed70e5c7b4c69305ad3d9e01184c69ecb17840168f1a9ec708546b982169bcb01246f24f618052177c18182049ebf009c1fe4f5d8bc200b42014f5b849e0e5a7acc0fd09393d5e2e085b90d593d5607c82f9026d3d4e016840089d313a42718558897f12fc3704f518ba611247464ee180563b827a7c4710eaa1dca7a6c5d51e970be41024f498096372a7a0c5f51e813d1e166833c9e8b175430a4f4388a6185a7a0c43d061d3cfe2fa84410c293cf60248f1c9e770c9c1b54f398c060852136c2f504d938260cf8e089e6f177c1024f35859a0f3419e4f338a8a1402798c5b7082d3cbe2db82029e5b0eb46bd4f2b824e358a794c15102093c9e01e819d00e53c9600f803f1e393c8e2ea82029e4315a42658f1f8a9a16aa136c26d03fd3c762fb85d51e37085c10a82051ae6080a755c5e104091b7e1c682788c13008422580708a3f178410140f78b92182203cceab09b2147a00bc0f700f2005c36f8eaa9e33007c0ff4f17808211140384e9d80823a72751c4c1026d1e9607c827d1c790a4e14987a4897712ec7514eab80723aaa78ac35f07cd1e2e13586210f153c4e1e383e89e23164c371877c9e1f0b341824f0d8c020852785c24d0b85131e26384028f1701fc12746098e861e2c3044f0987960fb2783cd871c1d39f62f88e7c9e0b173c3084f038ad61b1a780c38703ad3bfe19081729dfb0bf42644efb8bf6106a77cc56909953bde08d81049deb17341fb4ef387060d0a778c5f30c293bbe1d483e29ddb0f2c0f44eeb81020292774c2cf02093b9e01f80709dcb17cc3b54c5b98b63184625822718ad3b8e2c281ea9dc3131c3284edf8082105276ec0410f393b6e0108ed98ba60ffa6bfc3cd1afd3b5e2ec83fe9dab19d430b4eb3812a0042703cd871c0d39d636d80769caf0f3c721c5851ac935b62f88dba9aab15b40e94c5b9aaa316c1118c509aab08ac11e8c488f4b17f410a47a38c0610623cec5f508311e4e0de8e428f0b06f46b6478387463552326c5f90c991dde0d38e748eeb0f5472b41c9836e07220eec1b903b9078e0dc81e2839706dc0e541cd836e07320e3c1b7038d07960dc81e483c306e40f041df8372077a3a1c42b1d651c363a1870c8df31d0c37c47618f0a1e0a3abc7850ec11cde3c287568e031e1438046ed8e6e1bb23aac7930ea91bd63c986f48e571e7439546e38f461b8a03dc7a300f51d463d187508ee31e943b847318f4a1cc22a1c7770a851dce3ba85428ee31dc42a146e38ee6150a001c6e300053a660de8e989da717ec2094ed18ada38b272dc5231cb53b3e0d48e5c815b06fc0564df58b0237d26c1c3c91b05373e0258dce9aaf06f46ab4105838204120e8c1bd03a1074e0de81d283b306f40ec41eb837e07aa0f8c1bf03e107a60df81e88df7012437d4ea18bfe3a82377c0490ddd369e0268da69d9b0e441c6833a9d97124427e4ec9829a004213ec0b9002109de13b838704f93b1e2ff84169d6700647594ec18082386e2fd841689db110c27683408ef31764746474d8ef21d326b9c3cd1ae50a4601f8e1b0bfa0a341488ec09d8b00fc73f4ec38a8e13f2760c2171d7f0c7c1cb4ebd8bf21ada75dc021089e39a26dbc08501951d2e036800701951bee19b8db68dbf1b7c3a5414b8df6052a75cc32d1d6f180410946af8bfe1aba75ac77d0ecb1e8c3b24eb38b9239b2758c70507b13abe7018559020212726d4c04d1b51390607e85588c9b193435b44c5898a3902756c3b1072d0866024833704313aae26c84089d530cac3d04ea781021562752c0470835)) (q (ReplayFast.packedGroup 6 0x5fc40f44478bba111a518c395071206f40e180a50152009413a4a2181d6286600d8070942b06f40544a078baa3cfa502c00501a127ee02280d093ef284c1128a0693b7357c1ee49cf81ea03324d4c04d1e711cf638f873c933335443dc499593a6276c11389d0932307040de8e76930b26144fc823f14092616112822d1421260611d89fa92ff19f4308497d894e274c4c280d701b6267401d896a92f7173c4be46138bb2008422583fe894f184c843801f094e274c11989ce894f276c4ec8613094e19f44bbc4570c2d25d633d861092df273c11789d48c9f18743274969803e421a309c395071e070c0df861312d228844b78a3112ea0a640688473135125d63098995145e17dc4b78395071e08544c8829c92df129c4ca86131cfa28ba4b4c99513b6129c2e789690c2615442aa8dd712de3aa479f8e7f0a0241843ce496f8c26274c4b7823b143125a64b4896f8c2625e24b4c61311d7274c1128a008c2726544ed899913a6129c1ca83890b9e19f44fb82730c2618444bf81c30382376c1ca838f0bee17d42f9908712de0a6401482831e8625a44c0897712ea15442a5855512f613f426584a309ae23aa309c9d3142a266430985f70bea3522309c9d3142a0e544cc838f053a129c33e85cf0c2608546a4c225140e27fc23989a08c2710f43094a15894e19f42e7899903860e541c781bf01a227ac14c47d78fae1f343e382a90fd91f3615282b30f991f5e3e287d7057e1f4a4fbc4a70cfa27ce2e7863d0b7a18424f5c5f70c2126664ca899913b527063398dba9333129c3398d6c932f024c3e24719872a0e3c0e181bf01a21c64187499593a608fc4b5499381a203b2223c447097a0fea4c8c0f51b25263e30e8e04931707040de854b0aaa04cc77e8130931307dc13949838bb2111c1ff497d8cfa183a4b6c67d1e85259633e8616914b173c33e84530c1d129e4e989dd07120e5413c9087114a25b44b584a7004211ac4eb44a792ca008400f801d132e26241198995094e264c2f884570cee194a253c983131226441c4854b072615544cc830d09a2129a4b6c985210e25b411f846b143e00b44b9c23113e525b6118896d00a2279c1c4839504f2152c2ea823b12e608043674973844a27ea4b6c23b114a17c412b8389072a09e41c78293042a25cc2ea896d0b823a4a4b9c389072a09e42a8855513d61bbc73f89c113ee2f0433b8f4313e2140426d88c892db07040e18ddb0baa381450a83930aaa39fc4b948a587120e5413c85570aa20e3c2a585551a92262c14c88a5046208fc11d896d072615544c48995131e17542fb8e7f12f925b62a58557210e15442aa8d49072a0e3c4c58299114a08c411f823b12da0e2413c908b08d6287a845d08b142b11ac50a508b8bee0e4c2aa8e7f211617544bec5c312e7080434d496d8726155401689f313d617dc2e98e7f0b861a6c7328449178122961ca838f13160a642a585510aae15546a490870726229484883f312da08cc117897d12e617dc2e98e7f0b861a6c732844912f14246452896508d625d2452c395071e262c14e88a5211f03a44ec48a5838606fc1ca838f1316032414e44a7894e0b7c452496da11e00b4010896ca11f25d400f89eca10b0cac730498b931642144e7508d8af64132842d0851316279c1188233042a17dc4be5085930a421c4c58021210a422e23589eca10b0084119821b08d6287c4fe89f58bee08524c5c1c30382376c843801f13ea2594112898b042a17dc11f899493eb11ac4ba822513fa08542fb823f143d265e4fa9085132d27d6129825713e942261ce8a1d877e0f724c9c99308d628724f3c9e7043608c44b749e793ce08944b650878382070c008508584aa2622841c14503bd37fe2b783b11bfd080617d8200a103024c0e5507f8abe024c0e58fa720dd41f62b8907b810a156283cc5611f8141de6c88023206541d60b08167002141ce2488525099541c6125829ca0df157c238506d8c6a18bc2e1506b8d421a9c2e15069857201540715067879e161c0b481eca0cb15dc49c50638b7e16dc356506188ca11742fa841aa0bf1584825505d879e05540f4505b8b0e055c0f550598b0e055c0f65057879e05940f450558af2158482590538ebe1652828c59701be1be637c8786a09f154c2a78500a09b078c132c70f0b25097e132837304bd40e62939038a0970e8c04681caa09315ec442504799f22b042118d109d0719cc74150458b7e1ab47188010a087187c2345041876e1b2a81fc48f0a1e12aa806c573201940ce2b99032853f15cc6b7429b853e0e3414d503d82423a6280ec3af203940ee1218260a07304842654ecd9d9a0a6281bc5d5040d40d62b68d6ea0670edc1f150318eaa1c52817c5830a5616aa80bc56b202d40b61e482988e3b0a8c38e502b8da201da814c111204f1264082502587523c52811c3ab0d993e761d58f9ca0430114108501f8552090c316809304c1407608f81d08e4f176c101428b85161c9c23c501b8792360280cc6d90d961b347b9c5d71ee618f280bc6d90d9940561d28fb88e2f1c5c145437186e20c6a7d5c04904211c761cf82cb069207d4170871d04c91c962ed82008e2f1c5c392470b8ad23eaa0e6c7210e160732809c6d700ed404610085df0bb61b3a807c24305520982806c3b70d99402e31a8deb1f8540261db81d48e3b) (ReplayFast.packedGroup 6 0x151c27f5095804e132a849c1a103d942466ae908b877e2cca841cdb90a0542060ad840d0a0541fe1078d8ca0fb11ac669504b8dce0382764c1531d91410601d8070a0730ac47ff5017829a3faa7ffc0cd16351e2629384910f113fd61e281e29fdb07041678d709f9f14b40d94f39818a3ce263cc20b18f13f0638f87089f7707dc7154d519aca01f46a847578eae1cfa7cdc117025200427c4c75508e13e0e38283de9f03357c0f14f67a0ea07b279fc391070e0c1a79cc0c300213bfe08980109dfb0c1c184802904051c06380873e9db70b3c00847179bea0f1438b49ab807e26aa754c81f06191b9e373873e9bb70a646ed829c9d2730845e0822117a539fe01384649cef0efc05989a09c530ac415e889c9c0300947914ddb808a085a6ebc1d707c6008c35e4da39c022f8a168c2d1072d364e13d830c9adb0e5c12485c2948f0eb45234d5183da359402180ca9a93357c1ec4b3d804e100a59cc00f02e51a5634a85c2966f00fc1084b33816616040f14a4983ee09da523c275148b0ba41cb4a35825a0762519c493099128ae3a083de944f0f3c1cb4a25849218a24ebc3af13ad288e0a4857f03c1287e1ac83e084f70e4413d4a1b84c2285e2388a138e6e1c8208fc11f075e0762508c3af07c507e61d681f9141f091413a4a0b812241a2504c6470c92170a501c3c51f1127fe2ee8f668c6310b431849fd837a41f24fcc3a320fd27de2ee83fa8f9b0ac43e649f1892240e24f7c57f210527b61d08fc0837703fc77f407b837601ea4f4c3a3138d25c602089708403177c1004015885a00523b9c0190ee5277e01e8f8093bb0ecc7cd49d78ae23eea4eac5d5040909b6012826c93a70f2c721497387520752322c5db0c890bce1798972898f1774263451f805a147a4e8c3ab202d273e2b990408f4701343d149cd879641624e5c55f0b29271e2b39080938b159c75890809387161429885ac9383159c1ee8705210126f66e8877904e526ee0eb9077014d26e609581d8936f0ec409386a9061126c62b2904a9303159c4c044f38bfe13cc20c49ad87663fd24d5c03b0535269e04f901c934b050c2cc49a38aee15842c949a183c63e0c070499b875e07524cac57f028a07824c8c5130b2d263636b8da28a87158c2a1498b82aa0f3c19c498585320a7403e8fce9303023c0e54645804a09c4103461b8c3619124b9c0fb1ed125c621f8a2092cb176c1378202898f00ac26348eb807a03e40cb8172914b2294475823f045a2cda475cb3d044a2ce2452ca471492089c527481d948e086c52247b596662cdc10f8a488f5305140a3887c8f4f07040e180308d47001420b469b80860342318c18910390e4e1c987a902161ed21c9c10f021a1e9a018c0250021005e4ee8031002e26141c9881f094e013401880170726207c2538985008a1a6c11f89ad144a11cc51a8631145d1a6e0188017130a0e4c40f84a7008a282c4d1847314262834318c5fd13810e4e1c98a11047227a21c9c23f12e5005e00b896a806339f400b896b00620e4c509823b14350e4e00b8971103e25ac01884a70d360134318804508e60e4a318ca0b0476285a1c9c9a50476268a018c0310b9e005c4b58e7d1d2e263433e88ea806300c400b8971103e25ac25380490096010c73e89f7072611cc505822513fd0e4e4d18225134100c600b8971103e25ac2538031138a08944e18e7d009a01144b2403192e2207c2538017072a0e3c0df86310bea17dc2f8804f053200c44b689ce806318c41c9838f0bee0d0c2a889710b9e207c2538005040a005c4b5869b05f63d342aa85f50a0e152c26686a306c23d744dc8225141626ec0188a0e8d4706b41b54631914a18c234dc69b130227e234dc22504522822318c3930aaa25c440f84a7000a3c8c2e78205002e25f430886150cfa18c42e1869b0d463d7422e804701e61ffa452c971103e129c0028f230b9e081400b896b071e0e4c4c5833d132222944754991872a0e3c02282131cfa0a724c5c5cf0726155417d869b1ffe184240fc025103d25c62e7801712e217dc4c586110cfa25e24c5c01712e2262c2fb85cf0c2219f45e049758b9e25d24c5c231131526361ca838f1d723fb473f498b8bee173c308867d141925c64f389f913d2087c4b8496f805626424b4c15d035d235e0cb806c903f176c1388202802f207c4e8803f002e274c4b4896e903f005c4ea822313a5005e46b8017103e01ac0348e29094d207e40f8065210d207e40f807091af005c0ce81a900c600ec01f8041132a15442aa84ff072a0e3c1c985cf1cfa3bc4150834312ca27444c589a71456289c51182890632136c46b498b93be11cc4d589b109b20c6449349659336262c4e34017802e259401d803f008200f44e189c51336271c11389cb1cfa262e23989cc92cb129c00d9086802f005c002881f8036129a00bc01713b117ae2288eda802f005c07584a700c200fc4b289948063207c4eb40178c2604f42a8854b0aaa01d4036841d08aa115c21f8031007600fc27f898b099626e44db85db040609c400b8a1f137a289440f8a32802f17ac11389a3131a283c5058017137526de2aa854b0996154409e84ff136e27b44f7881f13e2088451949ef944a08844f749ed93da088450f49b7937a08844db49b98aaa152c2658551027a13fc50189ff13fa26e440fc4d90946))) (q (q (ReplayFast.packedGroup 6 0x473e37b89e8a39b343c6958429157d3ef61d68fbc967b176459e51cb803a0c328dcd1b911053e0606c80d71471364e51884a698c3129c2ac40d596462bb406a8a6e98a30104625c01f00e12a0e38781e084cb15ec13281e094ff0efc7c04a7d803e4102522c2f514890906541824114fe088411c8a7c84832a0c120822b14f929fe53f822d18952a0e5418c51043a08d453e4c5198fe087c5514a8398c231441148a82990f321c6c9822104722a2a6c9ca81045a313a643cc6d158e087c643494f875a009c0158d929043253c413850b1041472657680db14dd471e1c88387061947162df849ca3870b3c8e149478a3214744a351c3822604123e3c043008a435a3e2c7c50f8d2f6676d8396850f01040794281850e0a045ec51c18ec216523e3c7c711320ae43e947c585861f12402c8050a322222580cb0104b231628dfc57b077e46f62ca870f03c546ee43582b90f7d46e61a6887ca36f206428c8930a36b151c082504d8af60efc826494f8a2614644a747c585560adc3e2504ba0960f8259cc00b16711f1e15682a30f8d46ce0e48711144546c6006800502711c164f48705220943e6049862d21f227a2448c3bf1121271e049862d138d3f7613c80291fb937ce2b78df30d952b7e0498adea35f394c7c981d0a1ab051486a51ad8ae604ea4f8c57113e146ae2b881d6a353010c0b751a78bb6081a88dc00f0012446a8ccc0a1023a0742199c3332331442e01d910b019146965738a6701aa2c6a8d1cf37040a176c364510d800e44328d0c007000a03228cfc01f00d91a5634a8558a33b3e8c39286c6a3370efc84f519981fe1a5c16b519784222cdc02481aaa32b0f1c1f6519386be01da7b3c5871ecd24ee1a9893a937315c41d980a1137146467d187250d91463e0458d90a31b07d45dd518b95d2394c5de42e387320b8a454c399073622a28c4c0270d79461e54b8a99084a2a4a3a4c4550e9146160288192a30740cc83b8136a3030ea4784509ba1362cca8bfc3471a9145f61da8396a2f7197c5f3517997d22fac32c8be687030f041c05143874204248a189eca2ef1a6424c82d6a2eb18e489e86c8a2e70f346c65171801e029284ec39d213945be29384cca2db0d5487989eca2d704d40858b58a2d30b4c19e5167879645961d383eca2c705140c8516189122bb28afc387224d457684f80df06f21bc43798da10e3611e432d8260a2b702cc4f751598d1e1ae28abc56708e1403e1c2833c82d30f3c0b449c7a01e3f044e3515587962632881c0af052d43068818706931741740aa90c11315454e13991498bb645228a8c2d3072d453e13a914d804a27528a5c14f1fd5452600f820483930e842b2810f0391451e1dd83dc94470f0c5115145805a3aaa8a1c7070e560b828a0c3c907d144fe004800d00d944f613c82752277009479b5139887e13fa89bc4eb17c944d638889e8a267092c4dd513187922632897cb05153e03545a1425d87360972859d1252166029a896c61d0bfa192a895ce27008e00ec22f5129800a04ca77ec3b11dfa1b3a893c29d05320114713512580160014053512387621aa42b786cea2430f441f6511f9c52007c182511d874a388a88dc0a703b14466024829a8e671ccc18d4e29860a38a410147958e461e520b2c16502be004288bd113222b012414b5113853a0a5c2fe8216a223001c037510f94e629941108a62a21b0014065510b800e01b287ad0f5139d442631586c8a20f12642ac510587360f7a389c71322071bfc0c851019c523dc41824e29860a177c1844a278ea211b246fc2cd144d22de71488b711bd1c5e1218716a1ff064408390329dfb0c1c2ed8efc916f0ac415388b683e3010c0b641698b0e05a40f847178c861c5a87ecfc104b543ee1e58d8098eb08dc63a50c1a1820cf253eca8714fa08dc54650f98e121c7c12f50bba17629a45e7822d17f143de05a80dea1eb0bf481950f38e0a0f7237ec6fd032943b62b290eca15f432400d90aea1e315cc81982fd0d9d43be2b2839d21db042c0e450eb807600fc14b50e985862f72873c15920050bc61c882f104e9434e1d6830304e2076254eca9d18fa087c62e42e9875a0ba486950e5821640fa871c4031eba009c1394eb7875a07dc75b50b5875a07dc85a43eb87960faa0b3c58702ce07c2870c3ad0d4e18ec36450df8dae18e434150b98be642e435c50dd8a9e026404450db847608fc1128c7ea1ab435438950d988422aca86bc2cd0671435637f8192a1a709a41cb50d18436298a867c1ed00863592866c3ad025202840e850cb80da432400e81d085132f3458d828917d5432600d806ca18f00f40b650c5872209ca861c01b00dd43063008045042942fe730803d00d942f685e823504522ee285eca65043a298a85dd0bb045608a453950bb97ae09045324c2f985e30c432c8c2ca17316ec30842ef85de0e5a3a5c03b0e9542de01e8172a16b006c13950b3801205ca786c03f1e1942c601f8216a15f002c0524d71803a0c2a31bc3d11ae107e631b81f89d6f02841394a358ae228d26d3ceb71b4e08440248502a15b0eec1a783dca15702cc2c089a0a1531c7c38a50a78dba2fba852c127061509ee1d6827b0609428e1ae8968a14318ac130509f966602cc7c2509d9f06260284dc71113012fee5fd8bbd04b22ba26a9c08f1aa542661ce8980a12f) (ReplayFast.packedGroup 6 0x4afe0d4819d0a052c8e2398b22a57b1b447e3500f878e403c78a52bb84b2094c65752b9952a08bc54f520588e62cb28f2c35f1ce932365e091e524090886638822119194ab61d392aca56f0d7c6c14d499a9247fa957ccad1926108464f435b874a0d6a918d23120f148a628c9228957b2ac49578abca56b0d841f552b384662f02930c0c124c14ac61df921ca55f108456744c1939e130481943df877a0f7a8f4cc0323d2308a956ce150522360a4e3c3a3138d4aae31689f896ab061c5aa528f8ac24a3a954d1ff1abe2872860c39d21814a9e2b0839d246d4a9691381c8a5470b3471452a188522a9a4d0c2c313411bf6876810b0df94a7e3aa8780a53b101c23a529b8ea241ba3adc75b0b1d37be6f783dca533473c3be5297876a1b3294ac47f00d603ca925c5190b221d7c8765249a4964922949c70f1be94a462b08782a51f16443af90788e1f1c3c2c84dbf9b7e37d2945c573076e4a2c806528d876a18e43644fcb876a3f2a62bc1f5056e315a945c63913754a260e4876909554a1e2b792858dae18e48114a0f8c72283a941c6d71bfd3c4e31c900c86b70d6c789528197e629a42148bf8a4ff108c539527d86c201da93dc56f099549e64f492318ebe165a85ed0bd246148a60859228a4ef160c27e4e77859239da93acb651711179e2f38ca0a4e7160c27f4f6f87963dba70ac3c91c2949c62c2926f8ada16b2936cca308563242935c3d120b149a62a283e2a4cf328465a842119292c461298b10a4cb32542118ca098b331642138431085a33b2555c41f084a2aaa55bc42b156d498e6028c13084629c28fcc57b078647e2930c3d11ac9497e2d28558a4bb042c5af50d9885e436273fc3d103d932ee1d283ec9737006c73f45e7997613845cd40f78bce10ac07b4ebf864a3afa92dc0eb2191188630e8621053949662db85bd0c7939e601f8e789b8337041e689f4a4a3067485b4fb987523ee28fac5850b592ad655a91f49fa31aa47e84c0b804219425c2d251183d2d965b28b8509b6306a5b2c4d909ae2e425adcc0b16b612845b24c0b894a128c605525789963fcc2665255985a2f9411e8bf6a49708cc92552538c0e224a928cc21084a3042927c5690b5549361d583e6a497492411b8c88a49333741178cac95fb15ac57e52478a5e3d72922c1a900e5235e01e88d6a48703948644e69803e11547344f4b80523d2a4a5c6431295490630086b69eab00a47aa4d519aa22a3291fc4ef1f1948862db86b695fb0eac9104ae58cee2b94240923e95cb2bf424080a91472490424080a915ce1204054822715c9490623d848101522b9c625823315c52bee12a8afa989700fc625523f81522bc291ec5a109d12c1e2ee8d6295fb120433c86730cee02a491e8b03046208ec57e8b0704023c0a91ec23f15cd48ee1d481d0a47317d430a422da21e08e41168bb8a183042c86090eca46f0efc2bd8df08e2f02dc38b5235816646fa919c585079607b289dc2fb22753a6e01e801d1d3513e627c8fc499c700ec0374b719782338c16fc2df16e148c65de8bcf043e29a2917ca91083e2a4a916c3a9235548ae2c18fd8a3f747ec50c5129801a44a2914c1c7244f1d7c2c8522587561b2281fc55d0aee40fc75a85909ecf0f2c7b3522382860f0c13252218db21b2a6b1c5690a46358a90fc9ed0e22265290ec2bf22093f46166835d1fa1486e1d38f148f231e443c05219868e0f6a90bc5f5082536fe05b8dbea42b01144fa4ab5956a10bc2148c909edb084c10885b71ed91c667bb8718a02f045480b49c38ad2270a909c5d113d541e61d09078a4230e5400b862b071209e2822c5b7208940662b590188f4b010c3d249c587462712903c39d240d47f627791fca41f0ef41dd88daa41b003c099520b87060cf2904c00b000a02aa903d0f303953ca60898f28a40b2a5410f8c72a40715ec2bb888ca403177420151ff877e26527fac0b11fe947f60258418a3f7002c00280a2a3f32a0c2ca51a58af6414a7c0d1a51f02290c06d8ad4a3ef44940eb507d905a147628e894c8df71bec27e4ac7a0fa2c8a55acc970846328a4a7c94f07f92aa662c8aa9156a2b1a8faca991522108454951f38aa6152426651f187621b3a8f7c2a7117947b615882bd11450c1e1c58383060d47ae0078009014d47a62358aeca3cf03f409951e5843608c45444fbb875a09d47dd8278950315cc3674a35875e28d211aca8104693bde24a8ef6a3c7299c5f3822d179947862178cf691bf06fc46f49c1874627028ddc639224534067cd83e299d7022c645c39d0395316662c8d010846346255ac42115693166214842f19d512e68dd82c3097108d66458a97046a3162794c4991e512c3612a82531619477e6e883fb0dc2177418551dd8ae6375a878c3b121e1476e1ce839b1075476642b808f0fe1253e016894ea3932224285888a85e30eb417850db87460adc4e24c4f92ba142c4ab4aa3876241ac3674a8da3922f8a543d0db151a089c11e8a86951b436c546822315452a2e0998e289503313c545821b1501313e1188225189d475e3de89e90f6120be047882ea3ab15ec37481de90d721ac4f488309def0b3c77b51d38bb63df2794c2cf1e5141f65f180d914dd12e63de82b72375031e0038005018d12be25c84ae9adb0eb46b64cdfa0fa337a8e8c8bb13d2215277fc0231dfd)) (q (ReplayFast.packedGroup 6 0x22fc5b3801917da00d4596803300261d1c376805d0462108c2168bc91836281c619401397da30a44bd8a7900260054620401392f629e461488bf16ce17dc9b58c0d13c6172c0098c3308a639946238773046211ac2118bc915ea306c012804d1e3900d66148e8112f629e49b58c0d117e2d9c00c89e3008a3d0460d8423006a017437587450ee6311c4bf8c41046211ac5e48af5004a3c724bfc5d1185217dc4bf4e8192f629e445f8b67030e05ec5fe86ef172125ee7408af526d630342fb8c2908ae25ec2358c409d0300fc6148457144122fe61488bf14f23c945e48f4d1dcd22fe45f84d51d02115c76e8c331d362d9245fc8bf1e9a2f246148f2514f2115c73c4f2584622fb200ad36b181a19f44b692131866005462348bf917e29e4773d37517f922fe45f89091d3522fe01f89f50bee42c41e68f35067a22fc484c457185122fe00e803f0bee42c4169801113ea278c7928bc91d0230cc9b58c0d1dce02ec95d936f080a107c281890903ea22fa9bbc2fd06d14dd611d8beca6e708fc5f65369a6d22f229b8c5e11e954dae9b58beca6db36e45ed5245847a49129b5d36d17924dac1198c3ca6df36e460d536da6da29e4614844b1ba14db69b5823f18794dae5f68c29089217ac6e88a7904622f22922d24517f94da610d8beca6cf0084020843900e14d96002841495030edc54053638ba2173c363536186be1aea983c1eb03d21514983535f801200140b9514b812e3fec092914aa62f07047fd9210a49349245e052bb879a0e1416982d51ff64c5a8a8c3cd048a0a5c10683b525763fec0e09150a5770ed41e682452422378498b4aa196e605ec5504affa5762bfa795c5271e55071e2b281c68c6f06fc31b4aab884e2aaa38bc2a90e2d280e2bd8a02991f15a464748d7803a235a765c5231d954b661d39140a59715a496c4e8188b23a027e8c3b11fa13d560cc8f548e33011c38c50b3887e3b0280cc5d513d534061d5901894572ce4859494f9bb2253a3b1c3af1a0114fe1e3898c86e70efc965428b877a14fc23c828b0ec60dcc5154def9bde164a9aed3110ef531fe1d98c7ea6b711f429a8e2c96330a0458c53598ace481a9abc66b187145fe1df917f14450b8e1a382cb05c54d561dd85791be14d4e37b877d1a9d2cae36e8c44941f0ed45074b1996322cac1418b1aa6a3023c931534f854e02d4948534d8dee1df44e5534b874226029a4c2fd06cd4d1e24e8fa09aa7354c84c5345895a3872976c3cd06854a26339829aa4c749740588f849f6b123c9444bc78b0a07b2579c5290b61096692785691f69094e1298af304b22f1c57150f3873a43cc87751c18af615841ee91c10e7d323e2c185230b5131c628c92fe973f15e42c84b938ae6074a18acb9f17260c545cb4b9386322e4c6384b9f991e2e4c5cf4c5d83ea0a8c62e525d8af63fd2725c47d1c95443e28c925c97af4bb4931422d845a443c5eb821f1789037e05980de8e2715fc0a28712a2db295c5bc842316ed3d3e0dc85811e9d2fa61d0916c978f09545734a7f94fe0f82129c259178e094c5f4425984b2095c5dd5343977a2f3c10d8bdca5ab0f34122829d037a0ecc1cb82d305aa4b549a0c0990142004299fc399058a0d4c1ec4f2b8d523caa99ec5f51d494cee048808f1079038e16380e2a6730a744c78296954b2aac55253379e720a72052c00b000a029299ac3cb1f39276e4ed81e0a6670b348015321801600149905331877a0a94382532f87a2390a996d3110e054cae2af9236a65305142898264a64f0ac487b532587a203040f4531587a24c52991cd5f1be938361528e0ca643161476480bd03d54c6e1d4856d1f1e4c6c1f1531f8aee4bfa98ec51313454c6e919930b13a53ad6285848f0b223ad42555319a31e41ba96ac24525a94c5e1228daf25ab0a5c6bd92d504e51b9e37380e2a62b16147218d6703d91c4e1df871303c14c4e1d886caa62335746fa52898aca4a22987c47d0b614a26087928898f70cac59b426f84d209bc1cb4b93862e0c4c63d4315973e0c545c9530d80d2018c008530b80fa008c6b353099aca4c1e1c181d6a60b15ac2c283b707c63e3c83b8e4303da01f46b353038bf21b3430e813aa603011c20a52ff8aba164a765c5831d952a0e2bd8a830b214bf60138b3d08064bee2ee86cea5f3187c97bc08108d14bd620b92f38b7a11a2978c0e920814bbe0148f1ca5db4bb4536841f14d54bb6216842718014bae36a84c11fc94ba601083fca5cf0d1c8a352e59f4a13fa971c01d007a03e40b98e5b026d3a0601f8e80a5c317dc85852df803601ca96ec6810c2d252e479864312b523a64a588e8a5b703f46ba838307c546961ce8561234a072a96cc4910a4613220e3c10b038d3aae016851f1e5a3aaa12fc1f504bd3ace04d8eb2a5af2e0c534817b16b14b562ed898e8f4f1e9c2534e5f8012397a190c1b5064206b28f1d1e325aa29cc1128bd6a5ab08fc1138a64a5a70d4c968c2b707c14b3e16183e0a59b138460952cb857a44123b3c0c120b91d4e3b38752a59337fc8dd86dca58f0e641aa83dca58b0394591cc2516463042961c47f18554b065fa818716b90a060578280a0a313845f040e1858e0154070428987923632140c281051131fe04f827298eb050c8fc4c5b8a324142110cc5b044208bc119821b18fd0886110821d18e9) (ReplayFast.packedGroup 6 0x4eee1e390f506d14ee60068005026d3d6e00780fb1eb53e267c48708a5db083c9764a7f816629fa982c3d126094a7e78e829a88df157c28b83f50b224a7c2374c19873a3062422c39d073221129dbc0910c5a09829dac4890dba30aa9d9c63b0c66170a9d8c579016a484e3218478a1bb362416b46798cf2122201ac3d1048a0ecc8cc803524263ce476490dd1ac900d60a6811100694ebe04787090dea4c9a9d6c3a103954eae3af9098a75300840da4b3f90e2252c59f53a78ab21a6424e53a58a62493a236c3f508d94e8e78d8535090d46661d991988cf3091433c867f1bb609d42db820490e302cc05a8870907302440478838a7430eec493539f924a4e760a1888aa73700a41025399820a00429cbc3bf111541a62b69068a72b0ecc9c553938b4e301299bc3af27153fb61de88f29d6f09141d983d1037e07e41688eb714123fb499b41739fda35cc0b952a785a21ada8d2d1a5254e035c8df5391904214e45f2489b855a0ae444d538fa04208440248eeca71b0f4499781ed029a3ce29c5c56d1f1e0f8c0119389879e30a403e8e42a70f400401853858ae64a129c1d0f500ed4e062c086431b7d4dfe29c8c34a6fb0db419f4fa385660ef46f8428b85660a2a2e5c1ff1f46172a9bdca09224d4de636d8fb8a6eb4a644e55373877e27029b7c38d13194db613e8d64a6d717cc9b2d1b50c213fe67fc89f726ca2e4a9b4ceb31b2146d62e885cf150104ae09590329c67009c719501783aa40f41c283830136025480b4a07940e416c08e811104f904ae2c38491023204ac75389fd20ea00442068e809d4f161c2488571037a07ac9848ea720e9281e0ab905920b6281c1c58383017a0f8c8da8eb2a5b7161c13e81eb25b64c22983d29f0b1d3fe60158ee11ff22a02268c4910ae24c1c3549123025a28d43bc84d0a6cb2cf454053158b0e3dbc1e58d9120664c2c0f653078ae61244354812d0a4a133296dc09520e94aee1dd8dee9dd312640b081171dd111de2bc8476a4d3053c0ac8eb2a02f405c13e8ec903d1496e983827d817a09f2922d05d20ae09f2909c3d11e7207a274cd057079e15c40f48d6502be153c7598b0d1d31415e05e90569d3336c474c5205876e15cc97e8b930056131c20185d91501278e1e589e31ddd1d4e36c85ae895311b43a984a8a3bb15ac36c85ac8dd7160c37551ab882610542db800507fd45fe1ff92caa1b7012c20b509d89fe426e2ff830ea0d30ecc6ab809907c6028498a50278ad6409a798c3fd07f6001479850278daa16b27fac5b908d13e169b283fc9d630e741aa8eb113d93e0e164909c9ee315ac1484f458ada0ecc6ab930b07c53cbe1fc90728ed31da48764f278eca12a2792c6db22c93c6e2c2856d0b5d3c0629785ac9dcf18ac5404edd88f60a42754c56d0b553a6e03581ac9d0f0e7484d4e818b0e3f6273cc3a51c4121ce05a80b310e5099e1338a449c8b15e46f746f98b2e1be48344d9ba2461aa47544d7d859a3dc41864031848a0e141698275006235ea67accf51a12108c6924cf5885e10a467a4c81811e3fd405882b51f0931ce3af934a988f0ecc04f8d7a90272fc45fc842117e50d2e409834b069e2412409c813068e2062621c56b0d9d2c367598f0101112bfe5868afe988304447594c3d843a08bc6394c33804645c40994c298b0a05940f64c1b82aa41740d580b9017a049260ccf83039530360de92db0ab12ff61588df097db0edc8ee4bdb8c561b4480647838ace1e0a5e4c2bf254d2ea69af8f269747136c26b8ba286330c642708c809723092c0444b67802204c409b809923552d6e1d981d696630e2c6be4b2d9832135c6184af581820a6a547cba31752135c5d3426f84de080a542ce870d9529e601683ee940f07440e9838313c715140f6497f84622a3a4bdc2251509207640e822504622cc24a2c47b0b6124262c288bf8ad61204722477387a62f623a3c3b10d590a2e32180b7051646fa37dc39922fd1bb61a990da8dd7124429185008bcb0f448be45cb8a3e00a426744538f421bea174c6890c3a1a2a148c5291b3501760fb8eda803300441258e251e5e0852009cbed002630f49b58c0d003210bc53c8421183601042158c33083a017203cd1eb230500d693481ec803300d400c8a78806b004c9b98c3c8033004c61e8453006a310400c8bdb007e01e46218013187a278c2ed801f23a62fb41028f1b12ca09a411e860317fa306c1748ebf08e62cdc1478b2c80f32fb40098c3d13c608fc1138233047a29e45ed8bc917fa007c4b28290806b004c61e936b181a2fb411f8227046608f453c8bdb17922ff401a846b15e900d61f88c47007e00d44f1826d0522310c03c8c1b087e30a203cc013187a179401a936b181a30a422a925b186605e40ce84a100f22e4201ac013187a00d49b98a78806b004c61e803508a72f241198bec806b00d400c8bdb007e004c61e936b003e2fb411e924517fa30cc1f88f271cf22d942678b5b0a06251202ec233248a007c5e4403580324db2019c2d3204d00660098c3d044e2fb200ac5c10c79004e0098bdb26d200642f88c43002a29e474e8c1b003e30a422b92f1240900667a28015121229e200ac01317b608945f6401397da004c5e4897b046229e2009c01312f629e44f18bed01b6036457a8b2d004a011478e40139d0225ec53c936b181a)))) (q (q (q (ReplayFast.packedGroup 6 0x15c41d384550c9e17c4318835b0caa09248a7463188aa17c4327897d018615c41d380cf0cee0b7c32a85b9049209d413c80250c2a453431883cb158e116485f8f170a0518c61d38a4707d111560618571074e465406180cf05be18c403a831f0ce242bc6d1867308aa09dc281803d233d19c69c285708c6315c406180cf074e01dc8b28f81158e0e34339827522764a3218fd0b30bf60ba216fcd850bf239ca16ec2dd05bd0a2610686310f4e0e5a061c74b051215c495b80c2851315c43a5897d0186406c4e683c9048a0e9c2c582892342385c7ef912728460b5c2dd8d89040a19c413a4289874e406c12283c91c6a385488985fd2162001433c8ac6818715c43a583c9048a0e9c4be80c31b06419c6ad8289063e46847ef8ebf224e389c33a90eb23c50c7e70a831f28450a2606185710e96360c6ad906712fa09141d3858b09123afc95682892342361c70782051d25122e70a820d25a9030e2b8874b12fa0f2412283a70b16360c0618d970916291416881f926f6374a6cbcd8312fa0f2412283a709124ab48d08369148a0bac13990331c55030e3a5857112fa44c4061448b86d2360a061c5711ede030c9e38587079207b46c18245074e162c244917d20ee365c361863b092213d48bb84e721c60bac85a845d0915365e12283a71b2d1b0e36186331f41508e1e48245074e0e5a956ce35255a2b1a4bec01712fa4e1e3158a308c630b5410793868917162c245853d0c611d2e3a586d70ae14ebe52282728e974ebc3a5541f858e354615688f88e9715c4a0f80cd0b0e0f2c4e6874b1aa1508620585f30a05507e2b883a71b462b1c5f1801b28422f4c1118bf507ca507aa10c03f166e3c54036541f93b2086c1138bc1184217541338204a83b0e440828e24a837151c2a284fea833021482146198b761862a0bc661184950561b0914ca82738c49a0541197c62f4c1138c20a81f125c35c540d89224fdc9f5806ea813091c04453fb9dae3b8436753f78042007426553eb807a01047ec41639b723e9419f403382c600ca0b6ce61014a05b29d7c58b0911365e6cb93f704e902d605980b510ed453e8a78278a2e330b45ea822717c905b68b8816c8c634fac6018b5d0c6229ba993c18114a53d9e1e58587037e07b47b3808509d53f7e12283a71fbe365a71bc22b17a505d60ba8a5314d2062c538422997ea29bc1148bd29a6f38dc9938d310cc234da993c65d0cce34ca6e4c1c11b91492e1138bd2a187029486142e98d120ba432a50dd8af61c3c92e4bb187920e9c71a8e15176236246c385051c092ec61e48245222638d400690dc952b2dec55f817b17612a2654a8a89044e2b02789c2790bb609ca4fec49113f915c63ff8943275e50242b886d11e2637fc4348957073a426404785790e061c249258d5d0dea20b48459327112e4fec47e4f138da23c4a9d7c943281215c4368928d0c720ed49d7824522794ebe2b894090da23f2c2b78639201a21a49fa93af11f94a962b085172549502e218842b154d492e2b0924aa81350244a152298af248a2a04c57127fb1b4c4b1535d94123eea48dd3fd187d0c5e18b891a8ae315c44a14f2ba6ba353a48ec56f1e55246e48e83f512354a7e22d802108c53eee12283ad1e5a09d47dd8683014a07dc94f45718ae21ffa4a7c3fb0bba253aa03c3bb10fd50162fa8502a80314f460f43df85620f7a2b8d4010ae221a2056c0af0159500e1a98a1ca8030e742b08d4f0efa4ffe37b8980a34b15848d253fd884230729fdc3b507a2283c75393f701594fd648c93f512ad4fe61da8547092e1b2c91a86cca13b055c2c3909d0f2d179612285e4a7ef009471553f5839221a29f9cc11184210842148c03004229ba9f8c0211dad49fe9f893f3084249fa9f9cc15085e29b29f8cc01180e10a453551078382441a940c021005606b23eec39d1f451eae940802110250e4e1c987b70f5604243ee53ef88c611742e98402a7db16dc20153eb8b16122c60f53e987660f8a8dec57b23794f9e3708f5f03a14f9631993e39eae2a029f0c62327bf021423453d3a7a60d2e1a5891ea7bb0b2415888f8a7a70d2c9e953db82d6058c00853d3a7a6205279fcf3f04e515c62b887fea7b34d046c84f338a8e3cca950c5b70be6100c23050d9859a0d0a823d04721b24a8467453d79c4a02229eac34f27a70d544804cf5a5ea156255eccf515794f462a48088a79f36e47bb8d8ca79b00745c953c5801e12647d04bfd87322ff2973c39925cd05460ad8150a46b18ec3564ea78c7235ea2b8c5711d4e250a866c82d0a32255a753c55f246939162c987870e82316e41692c712312d6e169917c93fb0ecc2a3849916b60f8c05081368ae3225c9e28587128615c44fe90cd278e3644045809920ea07ac057882d12ae23f41588c5a93fb4f144a1882d20ce15c448c895712560e641aa855d0a320eec7224571a0ce161c1d981bd092215c44eb8e3113723a9c4fe83e316ce359c02385590a0e4f2e23485c10b7a1ae29e4c9cf150218e436e53c78b0e0f446b281ed02c23ce2840c52d21014f1644b83b303aa416401a83b9128623f44ab82b1053e15742bc8df1073224620a8c15100214f0e206845c9d4f26e475353c1a5f218ec7e15307a60e41ba4bfc97f18a94efe1e391648dd315ec374925c9ef70bcc7bd8a81002b16ec00a53bd80ee) (ReplayFast.packedGroup 6 0x15643178469010a021c0b48f6a9017202c28c88c4905f02444174b4b8af24d3222ac77b1b4211525a0cd5b11a92bde784889691d321349118802906f496c2344223995a32141118cdc85072f8c612828317a5203e5338b5702f62e023b7d20901d905860b0907d11d215c436b880f02c2162c3b7480f82c215c4474880f0b2e1df437b877b1aba1b5c2c59155186a14f49438df5106d203e2b888e90dae05842c5880f0edf15cc4e78eef0ede30d2407c57111d21b5c2af9155101d23a60b0907d11d107ee7fd93b304f209dc1248e2503f6170a576c84d132f27a445848e982c2162c2418571132e15bc24888e91ed1271e6fa883491d3033c0df83cb0b0e15647b781ed183e3d9c612808509de23a423493f30b723efa4cbc58b280123ee3058688906f21bc4f48834901f48c44074285a77a36920b0c5710abe058406188fb106e403498a80cd0b1635445a584890ce62d045a682850fb60ae44514285850a46f43e182a710dd20de0b088fb018602a44cc8af68f671ecc0478091106d1ece4cb87b293334cec4cc48fb8ae21b5c7b4858b0ae21b5c24480c3262a02a406789c720ea23ea4e3c9c7184a2bb43218091119d271e3dd87d1138e1ff20b0c57102c24b0c914524391fa37d444b52319d6a21041ad923111a9201e4078df5100d48a61d58f091ed105862b886d702c23da283ac8412556228a7b4c55f0af216543bd8d5d245223f4415d381112d05862b886d7075606fc1e58587262a3dbc0f69067015e02e409e8161249a41d41a2882b2486142428c89570ade12441fc8f2f0ab2132409784691ed2496e3138396a487165c3bd877f1b421bfc0c8810708aa3cbc92189530216219a797c56f1e5d490e3218841021623ba415c55f10561dec6a7482b9b4215e441584790c86203a914c8931bea23e28f7c57913953ad646d922310ed354605a8d509b4f00ac9fd4d9b89224fe2292c2c1276d04ae292812a8f070af43c14ba9833a2ea240ec3b11b350c6626d831884df176c13747cd8aee3ad23dac81d0f690ad615a80d30f992cee59d8da685ff0ecca0942ef85fe0bba8d6c50b263d39e61e38e7898530f3c6145195877e501a753c3b51d4d45de061895ca2eb00ec9214d839b0609141e49211074e4eba75ac55d1d69276e1df89daa287065c971503f8a2640fa893c5610b2143de1db91aca1bf0ed431c86cea15f0ef41df8876a15b027407a5049877a1f6a7efc561073a37ba739c3b120d61b2a2b8c8fd1ce615c44a18897077a1b4c368882d12c63f7c2b78dff1f962464468835507320a9499183d89fbf157c2bd8fa1a19a4a4a50fc2c5143d39ce73988fc943b0e746a5817d143939ce2af8e730ae2225c05b91be9e2f0e6c7d14eb9848e09242344e738ae2157c82485950ef635746fa888291330e6c85647dd8556287a2b8c8fd12861f743688eb90ae22264806862b11a21ffc739809125361bca75cc6d11d72157c1de882d10d2234415280931d621d2c6ff89189d731b4c36885790abe20b443489631f9615bc86689571d7216423eec8fd0fba15c44a1855f0af216543c3874111a23ba61de8fa08fbb250c3ee855f1e2e15e42ca877d0dee3ba278bc3bd0abe15e42ca87870e823c5c41e8fa1854a441278bd33111a13ae63af90ee8fbb157c4a185790b2a1df437b87dd1d72203c31c883f076a161c0df8c8b21de022c13c8247049211a433c88ec9d73157c2bc85950f0e1d0475c83bd10d20e741ac83dc9d730ef440188d3873a0aac6f847dd8abe15e42ca877d0dee162c36e87dd101e210487789ed11da37fc46947dd8abe15e42ca87870e821df437b83bd0fba21a462d8dff1d711f7640187dd10553ba641f89e911413ae61ce90ef1f46254a739c091054e43da71ac643055115c67eb85709c1b190c4a04c0d87621a9c36449038216240a154c62d055122e600e80ec913f0e6c706466d8b0e3ba4336809b012a09f483a81ea8cdb161c774866d24b641d413e889e8cdb0ebc09481d085530aa433648998b0e06f42b983b71b2240cc83b92db022e38c460693c525f24f8a15ac2b511c20b0444c42b5856a0a9c45c4e15a3de239244fcd65071a4f4498447cd85921f3415e889e99fb3454699842119f9383e7cd8b929b2f006c9e64289848a0a226c2c5251cdd356600b93872421030e06187fe9aa32d243e04c45a2ca0e341d39174969302dc3ec4b3b93523ae4195850294f700842014a4798424acc5f149bd97ca2f541128a7092e337444de827481b346d430740c38ae2030c7ed80d885bf084c7f885f70d0503660618571074e162c16f807707da0e341e580d9019a291c4b8848514f60d848ba4a7b80ee0e9c1f683c712e20e3453d845721bd29ee1b48f810c724a3489d8d5892e318e434340d98ae2030c1d383ed07960b7c5f78c45019a2cbc06b80d918562bdc53d897108e63072523c0cd0b16122405a8b491676198c6a8497d923248c4434474b90d248a44ab4679892215bc2ac4671a81e140a32ac919228621a2318d4210c210b7e2b880c305be459c06644558af211e218fce2504e50b7e0618571074e115416f85f10c9e1954124827904ea505403b42df8ae2030c22a863100ee0e9c7c580cf05be0c7c95f46318ae20e9c06184551f163fc485d8571018611541d380cf06c245941c68ac70ce644f494644558186)) (q (ReplayFast.packedGroup 6 0x6fc2b78c85204618bc9e241418006161c9308160827f0b8c397906e8007000c416407b857a0e6c99540538572097a001c89702d6014c39b800301862344048857b0da2157c505807b0dea37fc3c090cd0b2101ee1b6805503f629a472c8ae880a7058495e8003a3de014c3be87510abe04fc03d816b0186000c436413f88aa000c4494053800605ac3e040038e6e11540b580c302c209fc029800280f70244316847080a71e0437a80b301c1000e2bd87810dea1df43a8877b1b4235742af88cf166602cc23c847701220de40ef80dd0bde11c403d8141027e014c30d878d00051cde0b587fe88ab157c6a7889702d63f743bd8d5d0af637dc22a81bd018605842b983b71b2226ec03f873712561ef61e68e208e6f1e1c3a08bff128514163d880930f7911562af8d4f02d6030c0b0877d0dee11548eb913110d6426441944558f0e1d043be86f70ef6357450e816b1fba1df437b80c323a105ae282816b100a22bc282845511fe225a397c7370e5d23fe0b0857b0da2157c1db900d0c5e1644866851d1be611fc47dc64911f522be28284550da24034315877d0ea24c622ccc3cd037a0ecc122809f1af63c4c6f09001141241fa282c505112d14f605d80bf002114162bd89cb0a7a1154282857b0ef635746fb89290f0e1d040b58599256222bc3bd87870e8205842c583b3048a027c63f8d7b0ae623fc86993c891ff0efc963857b1aba37dc47f459982d614142bd877b1aba37dc48f4505a0ea058422a857b132e0efc3bd8d5d03c602bc50783cd0a7a06f40b5858b076e251c16685050dba16624a3c16108aa14f43bd89970af60efc6ae81e3015e283c3c38741258e22ac90e89148b3315cc80692591ce514f622a8161132e15ec4a3857b13960f3429e83b70ae60efc2bd81bd0ef61e1c6ae87410b32078c09e80af17fe0b342828c4705360d0c32486b320da2a8a623c1bd076e0f341668397049614142b9820f041a2a8c8358e0f1f3618d46be4bff877e316a507c3cd037a0ecc122809f188e37844f2cf132671265e0b589428a7b027c753445582d614f422a8805a7fa250a22ac89708aa05ac89a445582d614f440284550b161b741b58bfe928f41d43bd8d5d1bee24aa402c16102d6162c29e86dd13ca201229ec16b02c2369483e89970da2225c2bd853d1ed621a229ec58b141e3a9c31c928d1f96177c2b7894727a60c0c3508a090d0e11fc075853d02e9265e44b913b1b4a05ac4cb513ba276225a5ffd1b917fd44ee2bd8da502d6157c0b08ea70116272c3bd877d1aba1bdc6fb884d191624824a3c58b17ea11fc29e894717ed41f66d2816b06d5265e2bd89cb0af61dec4cb8d5d10aa26944254da59b4a225a728cd7303f536960b0816b0af6369472891350da23da4866894320fa37fc23f891906aa2fd289ac57b13961dec3be87871aba1bdc3a091d1143b166450e88689ca305846d2857b02d639443688f6906da37fc8664f698da2157c7b48dff10d2489c4f488bd21de231a7b4c55f10d2489c7df4e51868a05846d2816b128623449b988689b4b0f3412283b51d4e454404e8097017e00446e48032900b35cc1b68bff03f70d5c728416b82c20f240fd8da50da239b47ee8f6902d63644045913b100a44d4878862b0abe15e498351359ed205840fd8fdd1fae05ac89d88051b22022c81990770792369436883a9037a04dc07d8505226944ee1e48e6d09a20da20b5c1611fae0f246d286d11ab63644045816b100a20ac8c1824d226b15cc0de855f278a15d4449858f0efa1d44884886c82d705ac0b04f6982c207ec1e48da50da23da489d89d7226944ee1e483691cd944d6866855f244624aa7b4cfdd02c20f240fd8da50da23da40b590cd1b22022c2af857b0b261df4468875112c64426316906e82d70f24718820d02d602fc14b829b072209341a186b50c953da66ad82451ed140c60fa886c9c630ea49168e311d6507ee81881fa932f1dec3be8d5d0dee37dc4cb5031a57a0582576c6d1202919563bd877d1aba1bdc6fb8aec84c70eac7b588d120620d6c1d180930e121c1c48c871f0e5604240fa82630ca907ee44b886903f631d62bd937511a107ee0b081fb08ab157c63a892a83f709141d383c90abe454405780bf262e45f46f082d303f6083c14c863f08aa353a83ac57b139540c67df86d706b53f7689881609f7f27b44f488ac9f431dec3be8d5d0dee37dc480c9ed1201360e0458d828f231e442c74e7988c2120a57bc55f0e6e11c2415d033075206f41e38e791b92460a406c6d707564a3431c82790e1f44ec13a45718ebe449a173d22713d105860b088fc84c70b9c1be869d2212098a0b0c55f0ae20eac0b086d115ee1c3c0ed882b12c5201e7eb88688e1f15c48aa88970ae245540b086d11f423efc387880d13d2200c8068d910c56201c045903120dd1c3e2bd9155250e433438788069f7f1c0c6ae88069f4315ec2b881611f7e3f749418fa09fbb1b447b388689f7f15ec2b881610da23efc7ee835b1ed724ac7b588d09fbb24644f687090e3e0e8446881f504860a8c049825a9f7f0f142b881610da24a1c8668fbf1fba050c5414fdd86b624aa7dfc9190af64a3a7b7c2a3231936fe2bd8dbe9ed744d46fb4f698752027c63f8fdd24753d9e6d283c71e130da403b4c858756161c1e581bf09224a0c2b786cd0d96) (ReplayFast.packedGroup 6 0x1e1c6ae874123fe0b843e8835925a10b8644b80c124c2415c99285450a9e057c5868762851300c42af895d0aee144c2c9877b0f0e35743a091ff05120b843e88ee90fb50b8682b82d18ae609566c880950ec505ce00180e3041200c42af895d0aee144c2c9877b0efa1e1c6ae87290ea21d048ff87ff04aa05cc44b425585a2157c45188d507360d549638d9120660f841bb808b020e095423842d1877a3ba496388ac851321bc77488768063157c14485770a26164c3bd87871aba1d048ff80311fae1f0c3ee8a1f0fb63adc3fe40318512157c2bb85130b261dec6ae91ff0f0e1d041688fd70f8600c450f87fc806318e401842d18512157c2bb85130b261e1c3a08fd70fc6412496342898fea027c2bc82d10512244451a895118e21e1c3a087dd143e23cc2cc895a85a33fb49cb80c1141d0a260c992c68413038c001820904ff25744c887870e820652104c86901c6000c104895d0abe15dc28985930efa1bdc10cc9e911a108262af827f043225742bb85130b261dec3c38d5d0e621d048ff82e105121eec41a8841109a09141e880c1069e0eec0a38297228e08241b842898b261df437b83ad073a072c876808b05120ee41dd920f232a1fa44918245018206fc89182d113c90a261ce85930f0e1d0414442e18aee144c1708357873a21a2170c5930f0e1d041de828987ba0a061a7892a84334f5410c85770a26164c3be86f705020eec480884c8503164c3c38741258e37bc1ce884884334e8410c427f8abe09fc166895d0aee144c2c9877b0efa357437b91ff05020a2441a863710810a2616683d50b160e740e590ed01160a2431b92c911dd0a2643b92111ae50a062c987870e821f7213fc55f04fe0a042bb85130b261dec3be8d5d0dee47fc14482e106ae03048a84357906a27b443d42e18fc641e43dd428991aa41e442042818abe24444318b4b13d909fe2af83bd043215dc2898e44843324445f48862832b0d6496741938e7e1d844e540e381c6250a0b5ce3922d204da062cdc9026d00c612283cf076606f46bd827501320a241cb8297018a00c20b0c1ed079e1f92071c16b0006038c4ae87ff0abe064c2bb85130b261dfc37f81611ab624aa0b0c14702c1064e2bb85130b261dfc37f805512320d5c0ca819303bf051444b40e380061ffc07181df10d21cdc46841df933208640ef8863107a144c37c41df83be27a40e39283118d0866434855f1f7e077e37b877d263a2572071c1df0abe1ffc8bb85130aee16443c086f500aa21a44b1808f01c5077e8bb85130006162c36b928726fd06560ca8193020e04f44f1416b80060b840b581df20ca24e44a085130abe163c3be87511fae137445e41df8006077c10c827f050215dc289855f12c6163c3be87511b22022c88488d0850309fc1e583a90b1614640609261264a388c2a28eef1b3237744758049009603cc57a8297090618946c3864b0c7a17c4140451992b6232c31688f30a3238d4916878f01164a6a28cc55f12b6252c46588f312a215e415485190f21077e00192030752157c4ae85130b1e1dfc37f81df1c460d148198107112e144c8b144dd8c5a4c6223cc2bb04bd0a0654090f11c663a8c230427f8796027c4ee923b0a8a39b48678ddd03d9086682b81731c623f5c6c8903310560254127878b1f364f8a0b9c0c10c3505ae170800302d606fc2f785770a26086442b9375117a4a3c483827f07a203049928245222a05ca13fc8e50b16033c7068b2a843321a413f855f0aee144c2c9877f0dfe1df437b800304320304992851d027a4d7c59c8fbf015644740768345230908662898963036e033c47e855f0aee164c3bd8da1043109fe2af85770a26164c3be86f70e9621a42af85770a26164c3be86f7036e27b4140827f01821e32140c55f0aee164c3bd8da11682033c10cc64313c211e423a8f11015e1374776801304320a022f7c00312b914761e582450e5d05ae2af8003240617bc289859302d61dec3be88850a3a357437b89ef244647440579151124105ae901886b112e157c28985930efa1bdc994816b11d219547d0836f1d6a360c0e5486b8a26356c4be478d8abe4dd44f68b4122a2356c456474b90ce27b46ad89168bdf480c2af893910c622344e5877b0efa357437b8df713da249c6ad891082cb364483b85ef012a0594992461b879e35940f485450c351cbe06091172649186e82b8e9902be3acc3c280ed003a074a22ad0771c7240ca170c45505c117be6c8809520660edc2b981bd079e415c7598db10ec63d6c31793e28a3b2214472816b12710b8600181df22aa250a0efc55f112e23f44ae816b878a4ca20b0c05506a2064a0a0c2bb231904ae40c86d31051000e09581df100a058400181df0da20eac890412b905a05ac0a081df02c2000c39787ff01221b442c383d10abe0b84806862b20de1d443be8b9f0a3a04ac86642e1928621a46b280af0f0505ae0a080c30006077c3689181133205ac2af874a84ab095417041df8bde157c30d81df0e5e0e6c15e9355125517be2f781410006157c3c6931510d622bc04889410c5a353c467d29b0ef922be98a87f090d74c5406188bc8f1b17bc0a080c30b1602a430d872f0122458239bc0910abe27a4384875508e218b44b1472f8282030c468461b82821ffa2f7c16108ab44c44a141dfa0ce000a0b5c6d70b0e))) (q (q (ReplayFast.packedGroup 6 0x246462387fe98b715e47d14c47988e030c8bb857718b61b446ff8bff053e21a462793ab224d316e623917718b60a7c2bb82b1077a157c1ab8df098b7311c15880c307aa162c9da858b23764e42623cbff053e3066468934f10d13036462851711812ffe018882c9363255c43489b111a122e601188b897d30efc6a44bdb875246ba5afc06503464e62392c7251f221a0a5adc14f22d11cce165820b144605243994abb88f23f040e54aaf95762b342108aae96832bd455f4b39870a3bca595c009000a05da57ad40b0dfd2ba60218ddf0d35294e5af8b4f0306294a560cac1239a10945594ac380560ffa552c04b02dd28160038a049517019c0308010949302745244a83a1c2091431c8ea7251a3f2c3508549141218a4341868720d617dc073829a943f0e7437e4a1d800a04c2507ceb90ab1282e31d86a5150127b602f847f0a5a4f0a0fbc1b305fa06b20f4c27704f207dc1c682471d9207b40f4854d017a213ca0e49e58d76456429385ff1d0105660ac814f1ff5278e02481b28c9715bc325480d8dae01dc9b7880c93c3416c794827c93bb3b242a3854503da07ac1c580bd04fa3bfc08249cb8dae49f24d2c2cd20ba055482b835d0172213c4d246c988fe18ac60686c90d0e1a8450449a5a23e06aa4cad2091329265e29c8416932b02ac092909493230b4c08a8fea9317418c4e7497d9e0e1bbc57a493b8746407a127c24f0f163532489c00d000a2a2a39ec93b12250a361cb828d068509761218ee90e7a09724a8ce950685251e1db91ae922301ac7e74901a13a416a47fc69d21bd23ae3b58215068523a600881251e5d236e09281ac8e5b090c152872d0e521c7c39d826117b6227a46ac3cf13150a261228288919f04740e948b3812e3fec0a8805f036522be76481b290831b7442048999ff603b2446c56718311c1615b870490ff18c430b486fa0c6378a144c767051121ae02f801088eb18fc23a484f8226048c00848498ae635bc8048841a01a3dcc4e7483d9446357439c83bf267d09ee18586bf04f520ae41580f48ea715ac3a948359a1a34fc2158d449057482403e80d088db158c23648178afa4a7240ac6db22cd20462b484cc90033fec13b47fd81662cba3f2c34d10291f8e1c391328fbb1a8483646558caa104a3ebd06d0d991eee2fb829a8f234cb44f4478f812643f44f4478d8ace18b40498f8913d11dfe166830c8eeb1dd4331917a8eeb4d5c5f547618db23f1a23ac40508e91d2e6d491e28e7f2f8c61086671845192e1da864a8e6f0bc489e472f876a18ec2e886ce8e232f945f3842b17bd1bfe67c8d2b085a2b02143c417061e0a1a37cc36d0f7a0daa32ad3010a71192e891913d0d9d18de12283cd16b518965ab84a317c9186e5548c59154917c654c8c97085a32d211ccbc1158608e469945ef9002205c08788108b3310b468345398bf636e414d451d8eea2062289d3411aad122e8f5912502dd0dbe2b786a91df90a0636b8f6684c7092c0084219877e487a018c0310da20864806862b00062574289918f0aee157c140421980620864368855f000621a44ae85770a26098a1a7cfb512ad098e2c8928f0efa246437b8dff21de255a10cc21904c620140184219843200c43689181000614741a7855f12ba2344434857705cd0d3e1a7821984c608641b7800300622574368900d139e175c31e851d2406157c2c8877b1aba225c4ca89ef07720f14057862111f90dbe1318219000600c428e92030abe257440285910ef6357444b899513de37dc1e280af1256122c47e421980061474901836f0abe16443be86f7043221a21b7c00306de1476289895c86df480c4ae88970abe05142c88a830ef61df41b783c50786357437b89ef015e24ac43488fd130245443ff4519916627a4427437786760b4c0b7437191ca385481d4281919e1642131c263128600c4368828484c7098c0018031050225742bb851322aa3da2131c00300620a044ae85132406098c7b442b58e224742131c00300620a0490188690da2157c1d588971ed6098c1e38dac8503000c0188281056a1b447e5856f251a1a7431c900d069e2154498810b207d0d3e01886d122cd0ad63689167126d0a0601886d11f9615bc31c900d0006162c410853905020ad444b81451712397c6fe8855221e24c215ac0310da23f2c2b780030b1614e4410889700621b440018145277e05c45c44281926e1b4431c900d1f9615bc41092030abe44c4431888d11e60f14541928f028624441ad892684ff0ad43eb41938af2064a104c2c11175064634e8ee720dd05ce1b7898081c7092c3de403181c600c4001827e80630824071855f000600c40b9837112ba15dc28985930ef61dfc3c38d5d0dfe1d048ff834f06ee06443e888990fd106461e88513018207a46b2813d0a8a2844083828103210dde437889910fd0d3e2bb85130b261e1c3a0920f09ba0d3c1bb44dd91623ba446d43778aee144c2c9877f0dfe37bc1cd88b1028e43fa1b8c55f27aa0b841b8895d0fd215dc28992ba86e30dc417093d50abe0ddc2bb85131bde164c8ca877f0dfe4c9409e90fe86ef4e8449383dd0e721cfc6ae8761134a2234930857513950dc617093d50abe483c4ae85770a2637ba170c39b073222b2144c3d10e5d05ce7eb87fe80630824071855f000600c40b9828912ba15dc28985930ef6) (ReplayFast.packedGroup 6 0xc440b280b70ade0eac8aa80cf11fa4e3c80882b48e531354188858b1286098e992814d02a6098c1d591551c4606844be471b877602dc26e891910c2234226ec165202e21a20c9c19325cd0ad6468879b05690f5647289cd11e50646248890082cb255c0b284dd05c613744ae8d91011640cc083848f0a1615dc2ae858f0efa1d443b2819109550b8e5f6905a82cb059426e903320ee3644088809504fa3b24776894282cb137406082e311da0f540f480b70b1640cc6c88841020e022c0b288c70e36248a171c4dd140e1ca46b8855d07aa03040f48579016e162c8198d911082041c045816505c622c2394c72907aa137406081e9016e162c8198d911082041c04581650e3624aa394c3d509ba03040f48a070af202dc2c590331b222104083808b02ca23c42ae850b11b20b8e2c7877d0e521d440c882e28e37090c1528399068e1cb444f82e30e761a7438d90a1150103069309325018215142a78153029a3acc58688cf00212cae05b88aa93831bdc3be855d1a9d137626e8c58936f164c4cdc77d0dee4fd2453c7870e824b4a26ec4dd12ad1d7e2ca875f275921861a389c089bb157443081e910d207241d086f70e761df48d684dd136e250a26ed1ad03d213747f6835307b9137683381e925ce1372430c55d0af221a445388611336414c0e448a790d249ac2bc80c104c6250c59588a7269a0722453c0b726ea229a595c55d235a1df437b8ceb01d9271e05b8846936f27342bc88cb1f661bdc3be8c4f0b1d266e05b89cd121d2186425850b0af221843be858e90c31bdc7d988d0909702dc48c451987563c5215ac1f50416314a12ecb2b241236cc05541f39e1618a205bc0b717fe266c0f982d90a320a2c2bb81e904ba4dd4419425d85b232f40f9c2d90a3223f41e280b705162ffc35491231fa218ac430899b11a20ad477482a504ba1ce40f98d5d214a288c1a289c110950ad65ff8fd1123e0ad4511486197fe02dc1b089b70716493205bc519016e2ffc14f855f05b20a2c47e84d510c215dc0f485930ef635744e340b785b214640f4889705b2146414584d5189e146447e83c50ac202da65ec51903d221b2382c573201a18bc73943739abe0dca28ccbff053e23443828519112d1c163828868979315842bd92990b251c165e483bf0e092f265e48bff197a15ec9a691d0997b0ec41b08cbc979321a46be8bc912c535f65ff8d7ba036250a4e2d055106521864e288609ae3232428588c499f3424439c4ce5816646f24edc14913b5333e3d082170bee118a65ec6d7228131fe16690e701c6213a42cc0432231207666a84e119c9038e0e180e28a332ffc65e851904c74c940a9814d0ece03041e8806504c514665ff8cbd264a054c0a6876707a241642c58ccf034225f41d88cbd17fe4c94667819903421d9c1e8905902a649842a28579018231fc6b8911701e603b41c8847f0116207497e84150abe2f5c2ca877d0dee1464645885892fb4c9406083d101e603b4131897d14c2009c73c4ccf97fe32f49928153029a1d9c06083d1199e0ec465e8bff264a1d9c1e880c10336445c67c80ec999f06d40918262997b2ffc14f8c5897432e8465e84db199d35c61e88d8117fd3166468886920aa1ffa623c013170e138460849bd937a2f925eac3cd041a43625e1c7a12162180428149bd97aa45c44de821b1efe2f0a55bd0b105352aae70b91a89553311c893461b9552186c62c8aab156d08fe11d823f17f1359600f91ca9a9301b48cf8d709a7f05f4993426384c6444a126c24d053933e61c8910099c700fc0364c8597c608cc6104a619b52298414d4b558ae63abc54046718ce213fa530c2971b12361c2fd8f0a931309141d68988934f0ab493148b596aa29822cbc6af009d0a2e45a828b13961b8c2cb48b591fa07a4371888b2702256a371c28b00061b8c45a48c3940620ea435c06510d5225632188948f234c2c0d9428b92ba000c14588fd104e22d4671855f0da215ec48e88690f2245dc31c8dbf1bea18fc6ae86870ef611fc41285908f231e4446848b5904e23f4446c55f1e55209e0f48896904b255c28b894c901701f4008471781e200ec03944d180ca0042145c8050e2e13441458962901315842ae885a85170a2c47e44d191fa1c5c0f48c8509a221542b08f2a8e2f07a447e8c8509a2220c449888d106513462688cf9134e165e018882689a334fc268857b053e165c0188809104a157c78b4597916a1c5c49a40b7816e4232268c29f09a2165c6a482a50566202c46180b70aba41326a4c4d1078a15ec14593110e721dec882880b25fe230a2cbc4d1236e4c443bd85969a7f338c4454cf9934e000a671c29f000532164ae80c304fe162c85346e38da249f21bac6f708d6072c1ba86e298f30d740ae86b5067e180c2814c5b829247e2623c75f20bd07a60f489188d330abc63c42d78d320b5a4eed10d19c507a65ff81e921f6250a4e2c50b10b92696285890c83d307a448c488d8ac20e7462d41e991fa311c1ea81e9100a162c1ea81e90dba258c1598bee83d326941d88639149222343688fcb17fe07a404b89dc911b269431c8fd707620ef44348bff03d2022c155888c934b2ffc14f886907622ffc4d283bd11a224ac152834d138931fe6b7901d013602544ee49e193c2048c4f0815700ca06b2623cc4711f931c68299098988f)) (q (ReplayFast.packedGroup 6 0x225c94a80f5090602e404e8345115d14ce403814d00d615842c9877d0dee39ec9d64483829a11fc03d806b100e15840e280f501e6022c04e80970f2a481c24180bd077a14cc47744c986ca06d2241cec90d3511b61e183bf123d064e06f8878829b25340a6858b0c2e258c3038483184105562b784cd1b4e13220a6c94d029a44c403d814d0af2201c2b085950efa1bdc3a885610c723a9c04593ad19162414891846d126105360a688fd00f6037c40385611e56225a0a6c14d100e15e42b085950ef63574921414d80f6201c0aa89cd029a02bc3ad415585b201ec0aa8943032624aa0aac639076a35a4833905d20ae05541e7854d0a8a02e486f873711d623548318b5f024a452c07a81ad097a35a482e8545260203a47e592dd24fd1d6e2bc85610eb505361d383cb07ce3bb40a9814d033a22623adc95d080e14443ad84768a6714cc46d4845a0ce0d9448842d7848a0f247ed901b243615bc325862b0d7e005c8be8bb105ae02ec05f86c3024a45bc2c44807900e01ea415c35d18fd1f9e1e68ecc8f230efc376473787221cda3c7c3a30f1d1e068f68e148403002c100437387320dca3b3c56521c91c762848af48e370b246a946e3900a258231bc3bf1089179604e89888b1f13543714517838218da268c1bf0bc90a2e16c828a85af040c16b403182f200c2254c39d238111e63698fa287ab07049e242658bfe4a82100c00f1619037e14481e880f72344100876701be099403d43b995fe2f02179c60712c509964b98868840301ec13280df02ca02dc1d586d70ade44c403b86cb040221e462e887484cb099403d80df12e6059405b887b03ea0aec87c883284cb059444940df91a2037c4ab424f912a21da06fc55d049e01ec0b280b70756037c36b84a9037a40cc6c88fb92516273c7c59125042201fc179839707720f5467280b7128e21e4818887504ca21f21eac7e11b221b5c1d590331f164034315808b020e3ee43ec871d0fcd037e4b1847907aa0b042548d910116157406f43d588f202dc0b284a909a205942c580b7049e251c81883d489a3245c6c8808b0aba0b0443c80df9a9e1e0437a80de895311e42ae84a90af616543be86f7136112a623c8165138911e612787fe87ab12245e0425787aa2c0412b8afa87ab31bc5888cb6849f01ec05b83d50a12093c23c902509a21c6c035847f252a2f6c254879089a301ec1278479204a0f5428480b70a16145c035847f252a13444878bdb0952163a28bc3d5049e01ec23c80b7128e44c428b47918b1e2432396c7910369163e0fa8a63177208945dd447980f6093c1ea8165016e0eac89886d723221c8428b84791219145e28b858e8e4301ac23f882b2529163e4738f6f1215093e1ea850900f602dc2c7871b00d60ea40de903320ee364490288490a82044404a8eb30e420d7c0cc83e51ef60e5c127853d14c2118402785f726c91c8681981111b223acc902806b0366012c230936513e6418c540471b904a0f522c7c957109621a44e081c889a301ac296847f252a03d403e809b02a206b462089ed081a100c306846289530114667447983ea2f2a1eac3d52066041c6c8808b08f215044ab84a912990f5626880b707a911e603d816508f21b5c03b858f2066069c61a458f912e2f244344479816e05942c792030e3611e44b1471b922a3644045855f0c5a4c1a23ccd91011618b457b872108f1163e93c886887ab15ec2af89b684cb082c62a407b9286099403d91ef07321e1c3a0940280f701ec59542658e5a01ee2688265016e1c6c03d87e084cb157c132839b056e48da132c3d520663644132808b020e40240b28541111212a44434541a0663644620805f20124814296908113da10349b584608953157c1fa8517144e1df42c7854109512106285895286e70eec90c426584ca05941b9889684cb1ffc1ea9009016e157c0b283d5112e480c2c5884120663644620805f0736313c1df858b209a09946f780af027a0d1494a8537036521861c1915e908b0f1447246e98abe1ba23e8c14f13210dce1b9908a87ab0f545a591d08f2b157c4198b4b19150f561ea8c7510761c6c4e343d582ca157c1ea85790b2a1df48e7886c8ecf15ec9ba472d82ca21b2394cfb31f8224ea1a9c35318ad1c6e45391ee8b0f0d1c4ed44d182ca225a1eac1651065098e929888682d304e40e08e4082cb098c4ae81650b0e055c7388527092213fc0df856f1d120f540b48991213a011c04288e887ab161c0ab8e71037e149c24884ff0ade3a242ff86b90b8211a4042905a84c7098c804816484c713441ea857704c6158405b87d1115a1376639859489a320ec1eac57726ea21a2154cb991956136464f426382ca064413182a909a2249c1ea893889a3059480b81910552157c13180b7108a249482e876720ae05542bc80b91fda2644092801100ca306c0d683450a1237ba154c26302ca0aa449583d5a0ba415c0aa835f017226442688c1a8553250c26e857704c60594495905d0ece415c0aa80b9132204940088065183606b41a285091fbe268c1de877d239e228a131c729062205940c8858b0e5a1c6c465893922aa098c4a5895b07aa0aa43ca893a8323416c05e80b9024a055c2938e9b03211cb680b81bf10c6161c82c81570a4e124482d81910ade36141c185590172279482186ce8e531c6c394894303d2) (ReplayFast.packedGroup 6 0x72c8988a0311f9096e4d292871155072e02988aa8327014c06087e080a7162c0c980530dc507262b881c8832317dc19f405397fe014c6c8808b07e61b440c888d11fb6460447e89a7112d064636880531f720e7c0298d9101161b44806862b07e60eac1f688fd0796090c153889704c242a492e405390d206442b086d107e6064c0298fdb11a1014e9a587070e561c2438f808f07420ae40fa81cb00a6096c315837d204648942b7869d05ca043c4a9419190d215841f983ab0da223f49a587030dee3574398877d24ba225c4e683eb12ba3e2c1a293610aee24ac009859105960f04105819083270304368819311a245dc94686391f961a74806856f10d20f144ab419381821ffc048855f0da20ae40c9900d0c56285c12f419381820d3c3ff82b903ea02442af825105b202a443481930f1e0dfc23c85090256172c57c412b8abe11e42c6812b126111e606087ff20be1bdc3be8b9e869f44c4060847922ee030c368928d0c723f2c34e900d0ade313c1a78868869315dc1a4447991fa23441cf83f30da20a9c1218479201a18ac2af8091143511e660c83f288eb4d4446143f381821ffa1a4c50b15510c6e01e816e842303043e0419189b60c6a06fce531f26074a060c6d10182064410880df1231084680a828a81bf037c815819081bf2ffc36880df0692064410889cd1f8e0eac16c83ed071a225c43488fd07e611d48d18007000a019404e899288eb158447e827301164cb49d643f385b21b448c88f6f11a10846060895c81bf0fcc00183f303220b6436891932262203406f8b3b04260844293898a81bf06441d586d105b244c4406919107e6382c06f8475107e22840fa809317762ee45e08ae3044a03ac531447592e6273c2a08283a0c6399206fc19107561b4416c9131101a464470583f3139a464c7b780df0af611d423c8721137a30342b790230cfa39f414144798a5a149c41d88c5254a230223ac80d12e61504606847484232cdc810876f0421037e818887d01be21b223ac3ab226220348c8919312e6273c80685412066418c31a81a3034e084c30a8c8687e7064406083ab05b21b44898880d23220fcc47e446f84362f8a1f9cf6f1191072e1d080930c5a2aea0c8c943018225742c586e30da2000c0e5886907e6064448e856f112e24647e583bf0dda23421f9c0c112ba15e4368858b039621a437183f312320a2c54183b111a211e44fc86c910490fce4a186d10b1603044ae8003039621a44ab81c90e121d543818da11aba1b8c952894d0a5a11fc035846f112e0efc0f180af01de022c8378df90c560fcc343847508b911be060895d00060b640ab88448397000c503900d201215046c888970c56255c4a6808b0af611ba095c3a30abe024c0e587090eaa1c340db812a86933f5c42442b582a240a40084193856e1bb40fa83790f1d04ae23c81930a850306368858b018204ac7e386e282572ffc1a486d123261b441a4812b24fa2462095c8fd0da20d24060892b056a04ac44b42b585b20eac47e9167271e033c8c882b4878b142c7da434981822012173c38524150a8e247881707ea3c9c3ae412b86920f1439940df8546082c62440c1806220b4368849f1bfe03042af82d90aee13544348c4f05ce234454180df11fa04ac44b449f97fe1b4424f856f1f96234406088690ac215dc4f486f70efa12a423f85910a222532254c49f018221a42b785330da23f2c46889e90e121d542bb84a90a222534035850910d2234404984d51bf20fcc232845d20c23b94904804b161e136c57045338da23f2c46886c70c5627e2254c6d10ade3f2c23c88d0893f030443485610aee1354627922727e9120e2f78281120511e62b082e688db3b240f542d78b6e3a92140c109021a21420f0cedf082a04fe02380ec81832ffc0608fd70da22122060c6d1201a273c26a858b018245549c182810c5e04fa060c031105a03040ed86d1201a18bc4e784d50b1604fe2c482d6818300c441680c103c2225c819811120ee07a492286d1139e4034315869d125640cc0838d91011604fa0f0c8832066044483b827d0da240246c88c4100be0a7c4e783b71c66403426a858b20c64a540798537082624b433e861a8257157c94940c18da23ee401881e10da6273c34e80c1025640248198955020e1f32060c6d1201a273c01880c109aa162c2c4882d0c5e0b5a0f0c1e10da2403431789cf006203047dc84d50b16162440c82d7a0120a7c2eb8573037a1ab470184690016003c9b441e18da23ee440240c181822ffa0d8c14d17fd064e24f8df8829b11e42bd880700f6064c1448561038a162c0a6901b22620b5c4cd8594829b120c23c846d0af6201c2b085951256250c23c877b1aba201c511857b03c204f43be86f7029a01ac2548d4b068a041c0d8852d12b9120e03d819308f2201c2b09151015e46fc4a1447980f6064c1448896864309141e6915122fa02ec05f81250641064e47e888d032623f423c8897019e01ec90d938f1256258c3cd869888f301ec4068193900e158403d819305b20a2c47e80df0aee220c85788d2832701ec0c9894311fa201c1d0857908f2120c40388fd029a158403d889708fe0ef4035929501ea02e4045809d240e3b241a2891112b9120e40388fd074215dc2418479900e158423c8962890715dc0a6806b00f611fc29985090a16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82e2c08a7e83eb000c45441e980061cf20eac0030fd61f2c15287d48397000c4a441b9958e02b20b2c3e119f205920d8c6d5090d0536022895d00a626b41d9856d233207546ab902f0b0614ac7f392fd27ca002c022895d037a121c2349081081a018c1328461236a1a52022c29f008a2462061c365036502c62c2938c808b011405886d11f72014c05886d103720534022930520123644806928b011618ac03e88970ffe030c4ab414d8da205344a1889712c61ffc0d8892a837302c43688053037201120e4c5351289030e05980c283730f342b681bd076e40244e7900d0bae1ab46f08141848a1f8a058c053008a02c44b993790db2274457e8fdb1ee502c6029804501620504982889682831ffc2b683b71fce1b546eb87fc816305040298943008a4c1444b8d91011601149829195073215fc3ff8587016224a20d8c2c90df5064e16482bd119905060298fc9112e258c4a18053032623444a38140832715fc02283cd135a083412283990ffe440c6b041658006223a048c0910c5a158c2388f4f0eb20dfc3918524808b014c02290351231054e77181ed00f70e0c6eb404591fa1ffc029816500f640cc08882d90326364480483b70ada161426a81bd008a2fb44dd8ee3010215645aa8015802a1272022d033022241dc6c89009056215b47e4858505b213540de89ad27ca02640a980cf08d211b42ac8045008e127434889cf0da20ef426a86bb12560b2c1a3831506e6069c39c85e70e6206c418e84d9194d06c63cd83191739064e2b68585037a40246c890770daa3f9c4e7900b20190596029807b2636250a0a6d3a324e1052615987fa8257000c47a407b80f623f2060c3f517bd02c6164909e80f701ec44b87ff016240e2056c0030fed01ee06086d1015a01ea061c48f0ac6267c7a740ad85b203346a8900d1b220ea48198f8b139e19144b9906300ee084c0d187b480f70304368900d0c5602b403d90091b22022c3f88933117a158c1cf847114260dc2056d0090159030606083a9019a0b6426a8d91206641dc08880c30dae4e147c581ff224a05dc6a88b35162e04ac0a49030825707d445840c3819a354406186d9165d030e00180cf0912257c3fc8e3b11ed03060668d912012022c05680b70daa4034315888512663544247856313663d3a05bc003127902b6066857d110a239449989411aa2033c0dc8643091e158c90989af0dc901ee0018fe71279014e0018960806b1b5c4e58c4480630e0c0f64003825601ec1dd8031006a2ffc0b2857700a602dc0a680c30006406c2c592c9189e0d347ef407b825600c401a8053016e2ffc0018245029a01ec05681650fd24eac060412b806a2ffc6bd8002815b0eb446f407b8062158401a8bff02ca15dc029814d0006406c03d87c318e2221203dc053006a2ffc0a680b71ab200c42b08053006a02dc5ff8003203605340b287ff1ae646940d84035806a246203ccefb08b500d605680310ffe023c03c403190d200c4416812b0006014c03d8035112d04ae095855f032506c60298c5b1241064e0dc816500a633940598d4f06f647543bd8da10aee1dc426f847682cb014c03d814d22ed000e47e8031000501e62b0805326a64eb2001c079032607a402981b10abe072403d91770aee000c0b2812b80a606c43ff4003832607a403c81c90256000a0e4c55f00a606c440187af0af21372095c0530362064c0f4807b22ee15dc095805300f606c42c59287042104ae02981b110ae47642b0875e8007014c0d8800300f2064c0f4812b1046200c2bc8821039104ae02981b10ffe064c029807b036245dc0f485770396014c0d88003189e164c3be88690dee4d2a03cc079025620b20b2c053077a2ff203cc19303d2014c0d880030abe25742bb85950f0e1d0403c839907be1ffa03cc55f00a606c4001895d0aee16543be87650ef6368410580530362064c0f482d91b2209449c2816500f1094602981b10b16084606784890f363092105c0530362000c4ae855f103624cc3f88573206601ec285848f2762041c25588ff1281064e02981b1032504ae029812a839715842ae885e8327225c3ff88fd00a61ba2060c55f018104ae6da807a8007014c00180c300f503062bb80530b2902b60d880538b16064c37181cb07e6082c0958bff0da2014c060821107a237fc4ab886911a20d243c180ad12b904ae36881cb00a60304108812b11a10846946863905e21342060c0c1112d014e0608053104d03060c9858b0dc61b440e58dff07e603042af821111a2030c94686391f96438462786a1201a152c86e935d11f9082e0e5829f17fd04ae1f9819310d2030436881cb0122094405489871bfe04aa0c9c19303960e943688897256a2ffa0c9c57b03961b446ff819301821ffc5ff829f06c221a410888d125b245dc47e8c810415084606087ff03962ffc14f8869057202cc948420b9012210486e41cb80a624620c9c19303964a0c0298aed03d2157c5ff829f051615dc47e858f0da208448e48833036e2aa4893877d10da023c31c835b10fa0b7c44482ad0416123c513837518ed072e0c9805310f244c40f4419383264a0c5768bff053e0d8402988fd0b1e0eac36883f3039618e41f4838d04f2022c4d341cb8abe11d41538d7121b9064e0c9805301821b440e5825122623f2c8bb825b11fa156c86e41cb8326) (ReplayFast.packedGroup 6 0x14a2c5c48900a506e607981b88b0f36a4377858b08c6161c4a6458b865606749288c7b02e244fc2c4cfb100a5161e377832b083a2ea4254457d880a499c20f8425192d15ee0ba8d6b105915e607a80f3012e27ea2bbc179163a2c9458f8b2703460af45894573827614ac7f1456386e2158a2b8c6a9238d158e16286570c2e2f9a2a0c47d0a81017698b805c872f204c3d5865082570ab40954087810e0e5a2b0c5390f31150e2a1882c8abf1ea441642df80be0b7a2aecdc3082d042608488aa8ab704d425d8fac8a9716ec9104543826a05d22a0c53509ba01ac1a380f28a7f1d8402944f78ad6014a10dc4f7153a086c4bd4537879a3fa2299c3cd12a1120e299917e8503120c140884282130424086885c8a674b2c0158d62874b245408483a48127024c3e4452d87f6376497d45278ada3d144dd45258b4213aa290cec30b5914466698cd508462a7a286c3590fdd142e36586cd150a48d2199c5231d960ccc7ec44f792fe31f215ec4a30579137e05b8fe110a91376035847d01e909ee6ff86a904f60eb61d6836a89570d6449f44a99582473421884271a21127e2218ede87b70f6c4a0448f986229dc0c18b8e891b13346ea8c428913151c78f447f86da07ec96b4479a1b24df21d6c3ad0efd11de72d8291080111d65d18cda88e3135c26c8bb687e72e341f98a7488db12f490043f382f62d8a1f5cf4324fd0d461ac8351123d0c161b5830487d3294c1f4817b03122e221f4ca7102fe296a1f0c9a9242a118a1efc5dd18850f6e32188e487b309f477143c5872a283a1e0cf33205d0ef60a787728777017c03280eb01d24f5c43543a9a06a20b21d2c915021a216a09bc491093204da1cfc5830a5647721cdc56b26250e066868d45106a10bc2748edf15a10dfe0138ed886fb2abc1be84290846341a1becd1f085e33c21b9cd270cce347a1a6c0530cae0dcc1a682b306e21e6c7d880cf0c2e33021bdc37b245e2a5a1bdd265085a109c6484375a30e0dd4650843119450dd6213842919690dce99a894282af15ac2d540c3a0ce416c0ab89e1120202e424c886b0185047699085850ada310408e827d26110dc6303894c86b732ec784435389ee4f2c2ac434f8b0a392a1a6cfb111f90d262b48f00868f03943964261a162278c10b41cd874607341304187a5ae296c0c38b4e86430c8445a818d03162942190ca5d174e06245a842f783460bda18ec9b512d605ec4df4319894e1e9c1ca8389002e18ac13a8a14862b14fc1b442f1a636014a172c5d30bb21a2a02ec3ad072e2f6402e809d05c10b8e7fd801104ee376401742e1870a431216fc19d16bd0b6602f82148597114470842bd885636543a1421f985a136460a40c794ce034c5e691e3043e2eec8a689d5018e3e020e2c179038a45aa001c00311390ad60018520854f40f409087d10a620254934886b03590a9609386a909990a8e025803d08bd0a2e22f85a708c10a26231924708bd09965bb8b7d08422de212fc0a51441096e2b68d6f0121090e00380050bca0342109c10b16b9084615782ab0fd908261c186de83eb2fdc5348b830366060c41641e98ada28420f1c0eb22a506de1628bdc8277014c4ae813b0736078c9908fc91f6215ac484935b10d2246447e892b12c60a940db83730da2270c3948956836f23f4121894d036e1ce41c080cf082a1e6c2038a2883c7225c09d88690f2224620eac0471df5069e5b292cd002505960358616827704ec4688919000625842b581a712ba258c0ea8897270223f40b2883d125507561cc8fc905124d6c4e1920f125623f44a686d1068e0acc32183db0eae205a0d3c00312c215ac4ab895d10d2043c2b281a7112e0efc2bf93f523661c0c4958d5d03c602bc8a88df511f9069e4ae828926b623f44a6879b0a1a0a8a0b2c00312c214c43e891510a7a02fc0329317064104ee00189611fce234203dc04512ba416c03d905881230244022895d029a0b8a048c13b1b2215b40a6804512ba160c2959027037a41dc6f58559091a40243ff816505c2255c44b88d10122258a0c9c193041224fa0b2c885120e24cc45e8941073e024209dc165027601144ae90331b2246d480481a5032e069c4e7825f042218c20d3d1b5034e19ec54082110425069e8da863104b504ee0b291b5201204ec0d389cf20c618520d3c165034e2a0433d86dc834f059409d900920c646d430a413ba01205948da814d1b220edc2b9804512ba14b40d389cf201a418c7ab86ad0276125c84087971c4e212433e81cb958e1ffa0d3c04512ba14b46c8903320ee05948da814d076e06f436886dd0cf619d43058d4d150207a42e184970d1e1a4c84087971c4e0ad44ff807f072e370414d81d482cb40cc13281a7201205947fc80b7039602b4161871082cb40240a683b70ae601144ae852d02ca273c80690631eae175c09d86ad092e1e5c1328345016e1ffc16181f482cb01144ae814d0da209945f6905b016e0d140b24265829a251c0f480b721d2000c3ef83530f95097e80689cf076e15cc0a6804512ba1de44f890631eae04ec2819125082d07d600187ff016e07d444883d90e723574845888e82cb02b4161816483ab075405b81650159096e06c8d8b280909465a0871d23c21bfa109d0630d5a1a3c3cc85028423182c22284510a0627c48ac86b30d5907560ea8003116d)) (q (ReplayFast.packedGroup 6 0x2cb415782c511b901e60298fe7017a361c53d83b5105a119427b8e2d0b56160c0878fe11e0e084c894807900e5084e109882c821f00740874465859e014c05e8fe7076a119429484df0962033c2c482450a6e027400f815901e114de03985370ac70dac28bc35117e9142e7fd853d01e1137e0298fe70c2d12c61f782ce88cb14ec0308459262e20b436983ef1b0e033c6c482450df211945fc848d9ca20d42232cc2317ea263c71b43ef9842505c5f143ad878e0da2190cbf5063f308411e8be2859f014c7f38962854b3fec18f4115817a13dc02983b5274a01ac298806500be15342d883df02aa0a9426586a50d7e081408a880084f7014c29784f7076a1b3c36c80bd059e1c5c00f827a859f09c41d6830a8567014c2ce862b002e12c425d86c325f20a5604280f0831f225c37290890e02063a132c865127e224c4ac84ab073a4aa210cc8691286257444b89190ace0862109c0531fce13dc2d884890db2132c1098963058a255c3128bde8427137c109893082ff1e6c47e410f813a019c00f80211cbe09cc4a68edf0c2e09141328591019e05fc0878d2c84d70c84550817f03062952127c69f1465046e54a846502fe062452f40bd817a13dc08d82510e5e014c7f3824f0bea1842127c11b017a090e22e80d197ae253205ec0bd01e502fe30185f708bd02f608d80531fce13dc85680bd205e09aa05ec243017a02fc05d80530a7e162408d80110a2e03441b393d30af605c429484ef0a222532068c0bd017e02ec00885170486093c98b83b50a7e09142c484f717b23b6c14a80d107aa05c41b58305061220b417d857081a302f428b80d1017609142c4811b00a63f9c1da85b90b7a18cc6218275144a12340b886110c61090e12780d1017a02fc98b80bb048a16240298fe109ee0ed4159813504863b6c0088d6723ce1564234861f1886123413a42b3849e034405e80bf0176046c0298fe11fce13dc8178535109e03d4980809d08be05a439792f30c1d093e06880bd017e4c5c02983b5017614fc122858902363f9c27b854d0b06167436686cb01ea18ec7fd82710a2e093c8be828f056604141f782cf1c150fbe9a490bc859f14d442790630c1d0ace0b8826b8a6a4c041f7424f876a0e2c167850a81a302f4029811b1fce148c297865507dd02f608d80531fce13dc06885310a4614bc980845f0e5e183c2de80bd00862ba42c280b903ce03d42348d751ff502f627b811b08be1cbc02980d10a5e3f9c30785bd017a4c5c1278585017207b407a846907163fec25d8fea849f14c44168523049d02f602980d11fce14c44168523017a093e0678c25170e043e12781451295034608d810f04d6158c06880470d36014c7f381f5140a3e747f083ef0a6a20b40998963128623f4159880e84d709ac2b1c09701e90fbe30b845e84d7043c502869b01a227ec02383ef09ee046c22f872f071e0e2c0298fe11fce0ed457e86cf0d9616741e980f50d8609c42bc826b23ce0c342b145799d2e0cfa2b1c45f06da09ae29a861683eb003c00680d0821f046c0298fe11fce13dc1da81bf266a161405c80bd01ea16bc7fd809d185207d4135838b03ce15e4367863304e21b0c1ea80fd061a15ec1b3853502760d342b18853122a043c497457b835620b49e992d68af313dc1da86bf04ea177c24685591c0603f435682fb035620b42b8c35125ad12362a98469020a0c0c7ab426b837e014c8be80ff178d07d61c68eb91ae9046e08d8571097a09aa08dc11b060e07d407943079f3e014a0fac1f504d703d427b83b525f907d602984f71c5a15e412185792246046c24686a9076a03d43158017012e207c135857b060e4c2c5ec87c706a207d22bcc0530236123427b8e2d076a45140ac882d1cb605d40fd87a503e9056604e8158891b1cb407a411b823603d20accdd31409046e27b8159076a4bf404e857100a62bf40798489091a15e429e8517022a046c1b3457982b20ed42b884f700a61b3c1388e2d0af232322b8c4f7076a1b3c31580170d96014c2ce80f5012e4bf425686c282b313dc1da8159097a4bf407a41598bba13dc1da80f5013a4bf426383ff0d5215c437481ad02b20d92374c36d0ae3014c36c930e88cb2dec5a9818314ad09461288465129904be09785708dcb05144ae46e39912198467046dfa1ae0d421f7cc8d07de08a236ec881028a24d20bec17d030a060452c46d788b2185a369cc210d93199c5f1463189de117a2b1c94d0c621e748b643df9dae0f7c1ff45619b72007c02085611c3601c407884810db22c6447c856311c5194680686508d33253448d8c0e8abb36a47528296880f101c4a6416787a2370c2ae8655061e059a140c17905010b9617284028953424c1b540db81b62c121a8c3510fca206202dc05b1299118e23184a912991a560258efa8d2749fc4a6445f88be411c4a646878c3625321fac3f5129902466cc80908ca3367409a4645811e455a293cb1b0a4e2e0231cc6390cd219945f3463997de199c61f4635a7160d8c5344505905e1412318ca5716ee10bc5be462f882a002c00693468c470fa441645e7a5ae34fc0c345e59c9e20b22cacad915a6136456d45938a9e16b22c8cbb3175610845d6457d8afa49b493345879fc2053681a814c88a7161c19580530b061224229424d88d2188c126458f87fe2c1c1fe458d8b52) (ReplayFast.packedGroup 6 0x30e029858300f211f427b83b5018612440aa83c50d5207d489e40c389ee014c03c847d076a14b42c1894d1fce030c007800d07aa441c2dc85bd25ea183c30d40c380a6160c27b85ad00ba043c03c847d076a063c06181b503660454138815b02a222cc98b907b01d9063e02e80531fc20ed4416854302ea04cc04e802914921afc79f411580a613dc03c847d076a14b402e894d1fce06cc27a82e280bb043c029807908fa25347f08fe709ee0ed402e86cf0d9618ac319863b0b3e169c00b81130ab20454296812f02b2125c9d9818f0186084c0d684f525ba186a109c94d04e204e417c86170c361044152418f88fa169c09781590b3e25347f0882d042604cc0c7809d04e209cc1c6821b03d9084e4a6821b07d106de0218e2482b3471412c412f81fa040413d411580a601e41da84f700ba1b2c2cf86cf0c56005c31981130ab2169c368863b021e11f47f08fe70906125408a8971099e04bc0c782730df205620c7c2f91ef1056623e8971129a3f8404e81591f1a2f5a0acc82d129a0f6430b81590c0e09920accc2d031e14544a5412f92e225347f0812702760bb490b865507b62504303818e822b13dc1da805d0d9e014c03c86cb08fa18ec241810f1fc23f9c122878b04d203b40f081151dae04bc0ac81b7105a0d3409d893e836f05e41b6411588fa169c068405d821e014c03c847d129a3f9c27b83b500ba084c15982490d520b3c2c185850b3e1b3408a82450f1609a407681e102b20f7c5eb41158b0a160c23e894d12e2132c1388115036d09c60148159117106de23e858312e2167c2a8854f1fc204c409d82ed09f2078432a8271036e2502176c94d05c7185c30d42cf84260acc12486a900ba014c03c847d1fc213dc1da83c512e2132c167862b0c661afc00b8faf0ab211a4003800f02610b3e10984f7056609241e2864a8567014c03c84f7076a18ec2ef86cd04ea167c1e2424989ee014c03c847d076a14b402e8fe70492160c12c906305fa0acc0684259929a183c209861a849313dc029821300ba0f1412485590b5a0ed435f827904ea025c17d8f5708d1092627b83c5076a484400b862b0e1d084e029807908fa15342a985550426130c4fb4213842601e4029805d08fa0342109c24900f2014c27b83b504260174087847d059e3d5c12c42cf892212dc159cf8d04f706b431142599b721a442aa854d06ca0db439b913d071a09643178f8d096e06b212cc5550aa63a2427a8342849301e402984f7076a084c34885550a9a017423e894d1fce1aa44a782ed05fa0bec3538275071a091c1248d6d0c2e186c317841107aa0b8a10dc4f517ad084e2a6805d00a613dc0fac6bf0b590176029807908fa25347f384f7076a169c2cd84470d9a18ac319863b002e044c2578e0300ba1ab49d9824505f609cc073853907d5044e97c8469010a03b202ec4f7076a01e402985a70d9a18ac00b859b021e01741c8838d048e3ae41e2878b095e380c70e80ed03da27ec0fa849d0a5613941a1836a80bb13dc1da807900a6169c366862b002e18ec31984470b36043c23e8fe700ba14ac1ea8113013a039c97c82711ff61ddc2ac8525247a013c6cd8ebf05da0c12089c4f7076a01e402985a70d9a18ac00b86330b3609cc07682fb1b364f7c2ac405d929a01740f083ea80bb18ac00b80e725f201740f58559095e380c70e405d8c56005c04b92f90ab212bc701853b093a1ab4006835d07a60172087c05300f211f47f08fe709ee0ed47ea853f0db2274457e83071f3a033c31d838d071e25c405e810f013a4be41388113073e4d841b081b70b3614c47e141b78c2e253430d8da91f1a06dc4a582130cc6086a109c5f10cbe2e820dbc617129a186c0678381031e19ac5f5418f819e2b342cc8c2c82273e741e3838f15fa1b6499a894d105a044c2d6858302e20fa417e8131022b003420a8bd682272bf436c894d0b3612bc29d923d1e862ad41be86631579043e1da807900a62bf41838f9d071a02f429f933504e603b417d8a051e6d02f607583f104e501e602980bd00f2043c36c8307035216c2087c10f017a01e40298fe700d6185c27b902f1dbe04541da852d129a0b3c95782c5019e0f6c67e410f817a01e40298fe700d6185c27b902f1dbe0ed402f8065059e3f8429f850b001e250c09d81131db6043c0d4819f0612470c39f854d0d7e16ba087c06b0c2e041e5c2894c80f3014c05e80511fc23f9c27b83b5105a01e472d81b704261624122864b04b21b4435f827b0912043c0aa84cd00c2041c4ef850b1dee07ec434818f128509ee03c8213048a192c12c86bf036e0ed431580170df2014c72d882d017a3f9c29782b3129a3b7c30b897104f607ec4094259836e084c12283b500f2192c31580170df220b46ff81fb17e9084e0298fe7019e01e416782130a5e185c1f7421380a63f9c06781b700f220b416780bd09ee12241f785eb0e5e27ac265825905ee3d8435481fb268506de02980790db20c1c7ce8dff075901e605e84f700a60ed403c93350db22bf43a983071f3a16c480283f10a9a0e2c1c683c70a7609cc0b880611ff64ddc082407980a613dc1da84650b56154403c8213048a1be416780531fce13dc1f7872f0c2227ac2f987e706a206dc4a1421380f2014c23284f70b56160c16780bd1fce0fbc3978e9d0c2217cc009817f17d6))) (q (q (ReplayFast.packedGroup 6 0x22626a84db011202bc26787bf011e20c2267c4cf0f620b0c82544cf811e1f0a258c5050152136a212c21500a606740d4895d084a069c21f81570b0a225a212c4250d7512260e181c12619111e6a88ffe884b0d7476280690a960814705841d80a606740d48617088a115c244927312ba069c2a58e96842b111c20e86170962111c02981a903460854244842e842b111c20e8487088e12c401080530352068c02f80eb25d20ffc6e8842d0b6e154c24a886b084a085470544b1896210742238616896312c422381a91dbe132a258c44700a6068c26781a9033a014c22384b10852107430b858309963e946dc8799209e16dc88384f900ca0eec1018e0a89f3111c0d4841d0c2e132c6dc8c511c15132e2658c15185a0e3c60344df98060fac60f44db95ba2bbc57882bd15d5130e61a8c0f07d630fa23bc67b23d1107626d8447098606740d484771dbe10740d344db888e130c76f819d035211dc10f81a7099600842a583fe88ef130c23b8936899f00842c744cb89960eb41f58c008997304c1cb8c0488ef111c2618edf08ee096c26586bb06ba04ec3ff44cb833a06a4263c1a712b9130e23b844700a606740d4842909021ffa24dc2770f8911de22381db00a606740d481a3068a034c23b8d79093612ce7e984b18a8e3ccc7d29272893710a426a868104ca4ba4059857688ef034c4ae844703b63b7c6bc80b3080e2c82223c053088e072636a81c8888f096c23b885700a2096c035844712ba1ffc23b88650afe39da241cc2d09b62e2a23bc05100d611c43ff444784b6014c0ce81a9068a111c23286d108ee2154161820a88ef0144238c08f0166037437886f31aba1bdc0b9c173166511962c185b11c9210fc84b444780d61ffa218c5830c1210e4218432396122c2c26c8ae0806701a403181a30066389498681c3033a06a42b583b5205e0c8c21f85028863122427f442f80420ff4216c56924ad10ae6368c69071e3192214c58309124b941bd44278a92164a212c53d172109962c182651fb1108e64b8ca3071e32d216fcc95075a324212dc05304b6068c2b683e3070a35540d480eb012a122416f40bd8b0a07b41e884f7204e16ac6fd80bd089610fc22b8b6b173a32e464d8ca51982136415e421180f208443e94421834606a40ce8053020a16140f683d1221a3b8a082c58503da0e2c771806501d209f42448104843f087c5c5441d8a963bc215ac41d05690fde20e83f688131074204441f885a25321f7c42f12990fae215894c80b301644a643d38a2a25321e2c42912990f06213894c875b10944a6439b884625321cbc42112990e3e20f894c843710c44a642138436084a1c0c6e319b90df66e1855c86f714ac1e04281850217ba1bac0b31691086627b8efc823f113410c4091823e0242199c583066507ee0bc81fa823b044408e4211855a0842127c56f049d0d36069825a868713dc7394317917e014a184d2eb00a50c1627b8aa285f73f9402942cb8ba60b2a17bd33500a50bce1cd805285c7242402942cf89ee47c2146c3cd05190ace80c845e855715b46aa801d0f090a9676f921704a109c62e98ac284d7003450e42658ad21bac2488d630bfe132c20b80051fe509664a6837b1bce0dd2001c2b70556000a124c51b1299091e36687470d8d086e2388bb509c234ea0d3c1a724e9086641685311bcd084e5d78d1909b6348a05ec0bd0ff507d641b855883c7131c230418f8b06148202bc057129905f61f683c9019905566e891df214a12cc35583ff27ee35aa0a8c5b308ed043e301804d0b06106a06dcc8901b62a7a061c55f14b901e61618078818325340fd836d00ea144205ec6430fb501e616382ad11c101761da805309ee01e423e810f00ba03ac07480bd1dbe01043cc85830b7a0f5406085ad0ac209dc17082730d7e091c1e28e2510d613d400e8d6506da1792060c05300f211f402e80bd0f3216dc2df8edf008203ac90884f7076a169c274852b0a461b2c75c86ad216a01ca05ec3b500a601e423e805d018625347f384f702a2169c2cd86cd0d9618ec05e81a90a623d0c0be8155072e181c11e80c112a505f602f806503c61ab41e2849b1c490556029807908fa01741da81510b4e13dc36580bd035214c47f38f4302fa05441da84f700f2014c2d38fe700ba02f47a1819f0a6206a4366863b0c6611f4061810f0d961a8461f8be7180e2e2c1eb89630eea4c0c702833f062e004a05ec05300f2054405e85230b4e37fc4168155021e3f8410c40bd80a63f9c03c805d02a21b5c05e818f01d2033c61c8b2708e630520c7c47d030f0bcc4a640bd80a601e427b83b502a2169c23e8fe700ba1b2c36b80e9021e25341229151017a0d441cb417d872e25320aac3b500f2014c0a8859b00ba03ac0748e4303d60e34734827282a3017403c8053076a11f4061810f129a3f9c30b857d12c60b144a140c380420f7a04ec03d216e395c0b7405d80a6027402e807908fa030c6dc92172175030e27b83b500a601e423e805d018604546d380d0822b06d40ba882c81fb09ac0be81868187027402e805300f213dc1da85a70b361b34365862b0c66005c0898559095e380c70e849d01fa06ac2f3882c813b017402980791fc213dc1da85830186169c29585230d9a1b2c416862b0c66005c1ea81130a4a179c6e38133013a09c4139838d178d) (ReplayFast.packedGroup 6 0x2b665483971939027e12293cf052d026e29a882c812b143c3f940878a4a169c29c407b896e3d6201dc08703e900c6684857b159d000e00180530b0e16142b6807b023a35541f1809b012a3b24018400380a6000c1d7882d05e23e3c0f49337022e04a401d82550cda3f8413e83d912ba027402480f308fa12041e9809f06d62a1c7008f430469027e001803b03d204a408b827d0cda0f6404e80f308fa095402589d70a76096201dc00303d2045c99b83af1f1e20b4178803b013e02b48349341013202dc77180af2042054c5ee8a670302149a05bc03b05e2012405b8153855a14345e7822514d102de178835117b902b604f803b000607a40949337075e3e3c2b6882d05e206f41098153014e28ac5ee8a670102063489b409f80064cdc2ee4003905a0bc400182ad013d000e001882d05e2027e1b685df17b9000e6c880b70006027c05642138f8a1af4997409f81160bc4118823b013e02842c8409f847608c49c48363047e27545de4003816e01446c882f1013e162404d8e5300064e2410940038b12000a05bcd910696027c2c485e50007000c05b45e5813e394c04d858905e215b49c485e504270d8c109434b905a0bc4056803b0bde0ecc9ca863506b20d2a2f7c0ad05e24c143e245e5a2ea03ac0f78ee322860f8a2efc2f103f5054e2b6858502a50e0e5488a93072e2a6201dc03b007a235c8648d548077161477181ed00760e0c86540b785e202da2eec2f106d516661e083ad071e299c5f385eb17bd165633b84868ac3158433b89768ac342cc2b0859388fa014a2b0cc09186e0e5c60b45498f3216dc76f80eb0082007c7be820500e61584794852b084e0eea29cccfb1a620e5c68945258a7214942a483ad19dd14e66818d39072e346a184c28d18050ba61748cf7154e0f0467442e985d2107c1cd8d0e85d32acc1c78abe829301e43f781490fb10a3e02985a71e050a36537839b182105ae28d85a7099503ee81986d5139e364404a8309240a120429c82fb20ee0edc17181bd0b2605ac0308a8b08b2277c12a904501f61a243b5828d05d105ae6c88095139e41dc819830905c603cc3d285951dca182c19f870513f60a3c0b545958d12075422f4593a1ea0db222ec535267a11722c8c36d2315163e2db8ff50016105a2beccd3153e0fbc66e457b8736349212ac56d04a90e661cc8be8867737a46d4833a8af337fc4ab45778d0e3b5c2b34571927e18b445d456f8d7e3e622b3c5670ade0eb41e28ac88adf2ae410d8d1a8acf2b2c69c83c11a3915762ae8ac9155a0fac565455d8aba340c10d8d048abb0fbc20f8d38810f021c2ac4111822235522a4c5251a0904969748125085d150e1e28a6e8a7b337c58244b1896229ba29cc56b0daa401c17d453794e20eb4536452d9a5e33fc20f8ac489b729cc26d8a7089bf3d7c97480f48987130c2d284df184113f62a285471c5e13f2292c3eb071e3472290c08b2335146e6088c03072e3082062c245079a35cc062442388460b7e16f839707d6328228ac3831d1d121623d848489af2f9426b8be088f711ec02945118e9244e2161c3cd048a43aa15cc2c3057222ea26cc4d9168d142e74e822085b70b6c5bf45059e8219dc14d44f98cea0a6a26ccb4509b22c5226dc3eb14d5133e7f38052898f185c34944a38a7e014c09580d3098e39d436d819d04b63f9c25144c78a7e507a200cd870801109629a8052855b014c212876105590116022895c897345941d3838d229d12c661083ef180512963ee82f28947034c05480cd1f01120e59083c5164d11d600d801f05c110c6125824501450ac634b86b6825711d4241812b0b0a10c484983cb056111d60958585204e11d2241c12b08ea39d421242b191fa0ac44a142ef85de04e223ac43100f24cd409542ad855a23f2095c12b0863014c21884248897132c01593a888630f447ce44258586250a210c4810c2d10762e992388297052c15a43498dde04521a0c02107fe16dc3cc41558a820552162cedf260203ca157ca8f055e335c2708ce6855f136423a426594d22fdc0c18b8284c705c472f8e3d2545096e2b680451fa6257210fc407182108564d48fa9166e117a109d0bd1f523952104c2091b5d07267f38998833b07240298089020a084c0d485b1087e06749b084c684270224108c6d900a50726029839f0111068e2d883490896153477c4187887e10e479041058112014c1cf8035811200d430b819d03524d840c38edf0426185c4ad8be7055e14fc47840358112068c0298fb7033a48cc0d486db1fc616c46bc825f09663b7c01a9131020a1fd4438889b10722b5a082c9991aa21652044c03303520bec0298033020a022410a825b1fce47ec25c850515cd041601980b18392014a044c03300a606a42c290268067014c0ce81a9034600cc0448ee3020a108482040898066107410a8053033a06a40d1826316c230b404482651116087c2418341002502261318889094a128c61d8c0b180d00ce035806900a606740d481a3068a05e4212858308ca1b4401980b11bf6022410880bd87b62faa044cee3015e014404493dd209502263fd82c5017900ce21280530b0606a40ce81a304b6085420e806b00c611943688157087e13fc24c930d0aa610c426a8069068a05e402884b100663894044808b1106465426793590f61133e96782c30dcd)) (q (ReplayFast.packedGroup 6 0x4bc46dc85491c150cce1d6838f17e23b645fc430f835e06740d6430398220eb461042ff8c0a0e0c1e283ef192109961328c9507de2a5a132c21b07d62a42089c61f0225090685983411932196464d42178cce30820eac1d501e5075e05f836d070105367528da9053504de2fa8db9061e0a6a06cd27700a503060298023261603e404e8e5b052215b46fe40bf83f6147204cc0530ada0ecc1f18053026e026429f8fe1029a41a41b680bf01821e8413240c1876609141e68dc901824f6205fc05301820ecc12280bf079a372428940bf80a63f840a6853f06da41a409b80c10766432c04c8245042e4f4c02985b71fc205341d9856d03ae0bfc871853b048211ec05f40c180a63f840a680d9277214fc04c820d27a60d8c026813720d2093c29780c0826f014c1d9856d07c6014c04c8fe1029a0c0c002804d00924ee409b852324e50c0e029851300a602647f0814d076606f4004800d0932046407c830300a6160c30086030a0d0c0e0628216855f3fbc029428b80823bea132d3d3049d036602983b31fdd026604c80d900a641a413280531b2e3f840a68075217e01b4294804113fa49ca132c0531fc2053429f836727a63f9c834824192ba1ffc0b8894312c6157c1648b9681b3026429f80d9048209940298fe1029a0d9c1d9856d018214bc902828b03ae453485e428b80a614bc1d9856d037a117c145859b1fee40349e081d68183014c7f0814d105a0ccc29d80c10b4e1302132c053048203647f0814d013214fc1b393d3105a3f9c1d985830a4614a49f292050182185c2d3830313fa115487b85068483014c06c8fe1029a026429f836727a641a4120824f92ba05c435d82ae8483014c7f38fe1029a15b4120872f217221fc76584548483014c2c18fe1029a15b40de82d3240a3b2c9158353001636f206cc0531fc2053404c853f06ce3f9c06c879f228a090206cc05301b23f840a680990a7e0d9c41683b320d215b412785b70bea17ec205817104ca10ec0eb912b0535099607e939b0481093e029834b01b23f840a680990a7e0d9c9e9882d20d215b41328583081a093c9f283d52305093e02985830ada06f45058491049e41cc2ac85c308ce36c2132c0531fc205340b882648697014c06c8fe1029a14bc294841b001a460a06cc0531fc2053404c853f06ce4f4c7f3833306ea03641a5437580a60ccc7f0814d06ce4f4c7f385f50697121c2be433380a60ecc90289b907bd0c0e029856d0606169c1f18da70af90c0e0298ff70982418a04cc053076615b404c83e285a7118434340a18532075414b409980a602640508d568133014c7f0814d0a7e0db402983b30ada075c04c81bd048a0f346f08fe1029a0a6414b8d67067e0ce416980c516ce011c1998ebc860317ec178c417027f010409f42e19b52117a16cd21501e50a1640f8e010d1509fe2fa828684e71a2c8f191d31c1507763ce80051db1076e61e8c88837300840ed41b19b960ba20b4c21b1945058e0e983e307663962098cdc9026200a401182e082bb065c28840d380a60844069825b0509054e10880d300a6053403b93bb1f39048e2b586d50b5103a624c9272807f00fc02940df8c2e132a01fc03f02a606c40dc403f8a5600fc0ae80df0f121bac0ee922a81bf14ac0ae80e9035a1b8406f40e982a606e42d2852b0b0600fc0ae819d024603a4032816312d249cc2a9849902d20806100886a81bf05740dc811d0c2e14ac0a985a5007e06cc0d6868706ba095413991b10b0e037c7054273823a105c35a8b391886097e02e925884ab0cb484141b9837208fe295805283231854778819083ef1cd40d541b982ba06e40fb81b309fa08d6817805283ef014c0ae8428837305740dc819d02c506e60ae8db903ee2ce4799837b035a369c12885f50371086637083ff1fea13120fbc6b503ee06e618781b883ef13dc81741f5945a28bc10d8978807f00fc029852b0b06054c2b586d5090e16aa01fc0530a56160c0ae803f0dd63f6415381dd8d6a426c7d2841701da022602e9208807f014c0a986d900a614ac2c189f7007e15ac0a986c100ba404483186d50ca63d5c1ea80890d0e04e66dc8e0a8113017c032808926d204e44b4403f80a614ac0ae81f7007e428a0a9c15300a5048e0ae852b06ba058c28186b318f20b3416793b3043100fe0ae852b0b060d740b184ff0aaa154c28184f7205e12cc0918c79206a3ca418083030d7e20ac01f91e5023a1a0412f849b084500fe1ae81630ca6033c0fa8335066200fc16c8e2507ce07720fad0d7071a18a483541dd84fe108a094c6d50251076e01380f482a715ac7e94143846a02cc0a981431f2a08fa0a1c1db08f6054c0fa882d046a015c08e83c30286077438a86f50392037211fc1db08f607d4416823500ae11c442641db88f6054c0fa882d046a015c0ed811d26f203340598075148508ee1e982490fea160c385926f0f6d08d608e87fe8467047423d807483eb054c0fa811d0db6096c4cc81f50116054c73a819d06be0d8408e86db03b63c941d38fdb04260e3406682731eda22940a986db1fb604741ba41f582a63f9c0fa42138cfa12e20fac1530db639d408e825b0152067451c81531cea047436d825b01520d84572872515ce08c45714153823a1212094c56b0fad04762408052822f03a455b40b780b6298c539823314cd) (ReplayFast.packedGroup 6 0x17242e38cf2800313545e8822b19da34645d78d21006e0c4c25082b502961db4000874507ed08de233823f01be01c422b843f054e067417e8333046e3134634822b18bd08de233823f01be01c421f819d046e0c1a199c23f087e03a498684650a06115c2448bc31e1a092c19886c10d8a178a183c23f08ce037c038843f08ae305217ec23f087e03a498685af092e140c1538457091205740ce8307066633b468c8cd9043a320c5e18f0d066a092c75682fd1a410cce21f819d046f08dc5f94307847e10fc074930d0b5e125c28182a708ae12240ae819d18c6319c6348c5f045631345e18f0d066a092c7568c6b05fb12844ab415d88ce08fc06f83e7096612449f593f724f6057403842a788ce08fc06f82a709664fac30442a79eba119c11f80df26ce2efc1538467047e037c9b3819d17e50a9e1658467047e037c9b38269846e3052130c3bf016616044d042538a0617cc233867083ff07fc44142358ba6054210cc3e7085a07d4102c00719e905ce322874f0eb23574386817283ff1fbc238885482cb0efc743415ba08615620aac4f7046904e636884c28247094c3e7412189ba01f40794117847e056c18791b11fae045c00281fe822f08fc09c802a817b0bf416740bb80be00ac18781b30f42104c2db8f4b045901962b38c2f0cce197468f83c1159900ae02f82d300ca017401582f70a7e1464293839f01763e5c187402b80be0b4c6e88463023a02f42bb8567250200ac12f81b51bca08b205ec05f05a6017403284630c5602f40da8117224627dc167411788c604741b2803f027615c205ec4f70dc23b846d3802b096a16c41c4835304321564042808101d902ee74f825d01d9019602f82d3053e3fe40908973054e132202fc0bd00be01ac06f8467082a067405d81170c7e09a4032817f0d0a1de440f842b0846048c0b24065817a06741349249022e18fc0ce80bb068e0a6c0aa8065040a3c642db8daf079a09820aac06b00be037c2338415017a09a42a28125033a0552134c5eb00d602f402f80df08ce1054100c34b183d0596669838f19a9045e05e83d3022e01ac76a8c24824b05ac1e940bb85f602ea08bc06b017a017c06f8467082a041a05dc0bd01e2045c05d805f00d6037c2338415019e05940bf8d331a5a0eb468a411785f6017c0ce8065022e3b6c427805d076238a208bc0bd033a01ac02e8f190c2e4922088c19d060d02f606f854f0a8a02f4075806500d64bc40888200817b0ccc05e819d01be0d4c03b811d00be01ac23384150a8a250409d8155099502f608e806b0c2e067406f835300ee03ac032806b25e2047402f846707be15442a7854d017a097c6dd8125022e38641108f7d2292259413483bb28120ef48e14117823a097c08b83cd0c4236bc31e412580d6047412f8dbb033a03ac03292f10bb6152c0928b91022e21ac1e68b5a824b386411040bd833a037c1a9807701d6019403592f1023a017c23384150a9e15142a683db08464ba41ff8155024a40f46c3813b172202f21edc19d01be0d4c03b80eb00ca01ac978811d00be119c20a854f0a8a153429292e907fe0554092903d1b0e04ec5c88c2f07b630e41d683728a4b149433486671a4a34f41c78d0884830fac120428784be0a1a1fac3f5125d10ae67b8d0f072e34aa091c22f047a10aa029c12300a503a6074805283930724029423b8476014a094c12900a5044608880528bbb497c02945b39b3e014a2d8cf0300a5021e0438052824b0494029445d88ba014a0b5c16b00a503ee07d80528987130c029409b8136014a232c46500a5061e0c380528347068c029425b84b6014a2d7d27300a510b62168052885f10bc029415582aa014a087c10f00a5047e08f805285570aac029409d813a014a2d6c81100a516ae7fb8052884f109c029418f831e014a2adc55b00a515062a080528ae715cc02945a9a00a014a1cfc39f00a5169e754805287530ea4029415182a2014a2d2caf300a50d3e1a7805282af055c02944dd89ba014a2d1cfd300a507a60f48052854f0a9c02942898512014a1a6c34d00a5168676e80528b3f1d4c029459d902a014a2cdd30500a516669c980528b233c6c0294587a04e014a2c2d1dd00a5160e7b880528af7310c029456d8dd6014a148c29100a515ae9ad80528ad3323c029455fa3ea014a2a4d32f00a514e692780528a6b48cc029453195fa014a297d23d00a514ae7ce80528a53274c029452793a2014a291cf8f00a5147638580528a273f3402945119a02014a27ecfc900a513167ea805289833b8c02944b99da2014a259ce5b00a5126e2d9805283df07bc02944859c5a014a240ce4700a511f6724805288cf160c02944618b3a014a22ac59b00a510ee2918052885314c402944218a5e014a205c52900a50f9e2b4805287c71b5402943df8b0a014a1ecc6db00a50f4e2d88052878716bc02943838b5a014a1c0c5ab00a50dee2d3805286eb168c02943638b42014a1a9c59f00a50d062b680528667014c035842081bf067403580650682037c5f9833317ed037e1a0819d00d60d4c60f80530902037c2f5925486a7014c1a0806b06a612041b180df17c217ac11e8c1486c7014c03584810b320eb406f85eb1ba208bc5e2435380a64e9426f834b98220e3c60143419d3a014c0358065068216c49d285ab0da2137c261434180a6)))) (q (q (q (ReplayFast.packedGroup 6 0x8ae68683971a5106be0d7822b0cb2199c666422b835e351432e8cc6835f196c33486651981019608e8d870b6e13142c9837b0032044c0328617045630ba05ec11d1b0e16e42db85bb098a00342c98617035e0dec00c8c2f022602f4115c08708461974333803d071e341a0d7c2470b2604746c385b90b76131400680bd023a164c30b811d1b0e08aa05ecdd907fa019400481af0179091e2db8112845713142c981f38eea1a62032cde725d2019412c41af89ca12720cec11d0b26381a0b4c25f1b75027e6dc809e82b300342c98300825f2c841cb8b26822f045c1e08168822f2a4c1d68a98822700342c982f081d700342c9843b03c21a4a073c4670cf102f622a8363000e00142348c60801b164c0068455033a03ac23380bd242e034205ec00d08aa06740758593007d00360ce80eb023a164c00683630c2e00fe26d81af07de086c602400d81d6164c00692f7022617042dc85bd007e0dec05e8dcf0d5e104c2b68246817b03ac0ce811d0177164c263403f81d6067408e859305da109c97b85bd0b7203ac040819d023a164c97a84130096413c6c581f2801b164c0068017823a185a006c22b002e15540ce80eb01ce04742c9803f105a02ec1bd86931b9e13a46dc8413082a3b4c32a85bf001a2c6424e84bb07e618e447c40318cd2199c01840bb833a03ac2c981f3070500fe1158017033a03ac08e8593054e04bc1698db902b2045c01f849d1f1a3f1413d80bb096e2ce42bd403f8b26067407582d309ea00fc13d81b3017a0d9208bc593033a03ac169812f056a124427a827b036602f408b8f74856b067407582d3025e164c24e84151f1a25cc05d921b241105662dd8493092e0562153c37b054e1a4436342a7847e10a40ce80eb0b26127400684150d25057660e815d072e0f14558422b845609f608e85930c2d08ae2c9811d04be0674075822b08261a4a115c59300320e0c00b8555033a03ac2978692802f156400b862b0ab209f40de819d01d604742c9805d2412185c3d3822b05a636e44f3427d8ab20e241bd86cc833b164c7468f5f1ba2009c3bc85b907ce4bdc0ce8455095a15640de8389072a09f4843419d8b260a9c075819d01d6164c7a882a714e630b41e08c14854f3a342dc92f70b6e1de46e88f5f082e46ac233851d092217740de8389072a09f613a9208843f18fc61780650cb2328c1e08a988057164c214802a82bb2b3c1cd8d0882b70f4c2b4815788420b1410f895c8113125429d401982b6022400c837b04fa057412f815723fa146a13ec089003248fc00c837b0112056c13e8075051b304453783c50c2e308213ec429033e37642588c031cc60a320adc08900320dd41bd862b0cf6005c153815b087613ac6ec845f043238240d0c0072085027604e827d0635057e1e7815f26d9056e33d82a700320dec28d8019034214ec315801708c20dd40ad8ed6854f022491f8018834319ec044801906f60554214819f0342376422f87a3217502261f18088852b029420a4287858a146a132c3d5000e1e1211ecc9f072e324a044c08900320dec5c3823d27e2094e30b851a847b30441468a6f18060f1425f8c2116ba05ec08f415b895a001c0ad4219a5f20a54821408980320dec143801906f602248d58edf03eb485c258408980320dec21d8dd90112010409fc6170961022600c843b1bb208fc271846106f6372c20b925913b212c488886c280d306fc26081ed008e4c041e88db709d100660348617027e006410c808900ea0942044c069011104fe03480190432121c0928155054901a600c82190cfe19ec0fa8125080a01d400082a48033086436880690cf604740928019058901a610c825f02ae01a43cc816a80d3055c09f806884334fc40fa813f043108de65a8a97078a328210ccdd907ce162c2b741f58cfe19ec03441af835e136a09fc37b01130d4c315861703ea08640bc848704be00ac00b8113082e104c2ee813f0922045c1d480888457099464b8cb5083e2a6210cc82d03ea185c1bd821914e630b40c481af1f2e2d8210ece5f04f508661bd81f5033a185c6dc91e283eb185c1bd93f1090e097c3cc84ca80d3118c12880691bb107ce26d81af04360fbc2cc41af985a107c603419d8a6e086c1e28c12832f30e4618821b14ed05760dc8ed682af19ec30b414b883a03a48d5849108ce0f9c0fa85590b1e0ffc5618005043103a66f383fb25d20ff42db86a308c5037e03a82e88123119c1f3940c80d312cc8d582a480c721cc58d403d86e6198432e8d1c806f0fac3308d0a8033119c2618380800308fc23380190002055a00fc5c3141207ca00ec2dd05b50066153823f007a0104031803f04a6132a000c2a7033a08fc0bc800100d200740d78019003e2dbc5b68b731d3a0fac5ba401f89aa007c5f882bd17ed007e00f84fb17e5007e5fc8e9d25ba063a00cc19d000201a401f801f00321e842854019803e2efc034803f00324b8410e8bd080330674034823f08950006233823f01be01c421f8457000230541538c0102f2135411f819d054e065c00c8c13057a08f45b4401999a2335c66c82bd16dd00061538467047e037c0388457087e05740ce8179035e08dc7b08037003200045f9401988ce08fc06f8071087e16bc2a380e90a0606740d7848917860cd400c833105de073c0484037806e33b42e68d20806f) (ReplayFast.packedGroup 6 0x90401a819f1ffa065c0c892e109ee0f8c267822b233a2fd45e0822f03b5072e3ff82ad17c5047e27b83c281cf090490b80e6820f041c0e5811f0352069400d901307c640cc11585731285072e1208045014a286408fc107039605e408f83090396090490b41cb8402041c073c24101ce072a100c51b020e10a47af410784b2041c13c82590bd6080213cc25904e9007e50487bb003d09d6174837f08c50966120802b008a00ac14a425788ce13fc7638500848f095c3e74241847e119c2c3423da7da3a920ccc7ff00260ab40cc42378d7617e435b8697067108ae00684cf0b66087c3938bc1249200345fa85f7187907d6212823f01ce07d210fc4a50b65084e1a085a083db08441e941cb893e12c20d3cc110a8630820d0d3e9014e2e4a0ccd0511701007600e8b7082bb06840ae415f879e057c0f6418f879605c20b6cd5102fe2d320a9c3a700ee0fb41e3815306d205b41e98069084a0a0c298416d9fb60e9c1f6838d02a6453c32785cf078e01dc1b4805d045625b4109861721723c14224843d0b7e063c2c285310a9a1ab493d81990ffe128c0d38b3e82a70e9c1f683c7071a01dc7ed805d06c220b40e583d302a6087c23d867d00ea09e413a816d05f209ea10fc3d31e0e185c85c8977087a063c0b8821e82a7054c3ff41cb80ee01741158ecf099e3d0c0e5422b8a7e0174066421f891e069c4a54217a3420ff2103c0690a75077e27b85a8838b071475d80691ebe03d20e2d23f0a35055e94280a880d3055c2148421040e1084214815700ea01a422a8a6e80d310a4210815700ea0784416843b12ba0f9c0e28693247e01a40ef8a5a838b10a4210815700ea10ec4ae92170389081e02d80590f590786214842102ae01d421d895d105a016c8d581c5880e29b20d7c3df0785055e006843b02ad067600680f301e2010496f40bb801a02ea0cbc4f707c64d8a0b4c429084a0672018c429084a003426f80f3047e185c22f80470832097c4b1811d006200340b48d3701e63ddc0cb845e8343003433286691959067600684de832f047400681691a6e195c0dc840082d3195c08e861682bb0034657866b1a6100c60068c23001a1b24006803105963082018c00d023a057410b800d1a6e3b04018415d8cae185a086c36d017e04344a98003038a2192086c953127e245408688930e2625720acc00d14dd04e600680f3026a3f5c81b820705ae0a22092c00d17c504762128527001a0db408bc0bf17e9044e02e80aa82130a041d282bf0211021e1b184550ab2021c9a285bb07f503b615687fa81d746ac2338f3107ce12442ac858f07fe001c00292f481cf10a411f8f84817b06844c140bb88c2056a032c00d18062f8c5fa83d707e900c6006823d195900ae01580bb1dbe00c4006830300c900c601585eb006102ee015803125d2003425940ad829602b201ecd2f158a0f0468b402b806200340dc80f5007a00ac056ced908c501960068c1e807b0f9c7af40318062003409283d3027200aa01bc00d07a500c6006827f040100ae006838108ce0b1200bc117046d003601883e7001a164c00b802b080a07847d2800108ce10ec2488e6f27ee399a015c017098a04742c9802b0bd6008430983ff007a361c01b403d802e00ac2f584c50c260dec0328c2f0b2645e401e83ad1b1d01960158593002e008405683fe8057164c015827d02d500ae08e85930c2e164c26281f30056005c08e81690ac100ae2628639033a131408e85930c2e06ba00bc593002e003407680bb0056019416940bb806200342c9811303c21c642de93df01cd019601580eb006100ae03284c50b2600ac2db85d30bb2044c05d837b006d00ae032800d01da00c4262811d0b262b0c1ff8007000a00ac9ef92f5208616f40ac837b0c2e00de01b81af017905668f98653017500ae006859307fe00142538009158600c408e80e72356021c30b827b00ca00c41f384c50b2600ac0b783df0706006405dc197043e159a043c3e708aa12b42ac4065801a03b4018811d0b2605649f08617005620b403280ad1586021c1ff8005094e039c06785891cbe0fa425e828e815b04746c34065823a056405d4031823a164c30b8030806f09040d78cbe8063164c056803700ca0fec0068031197e2c0c2358c96806300c40568037098a05646c740318b2601941fd84cb015a00dc2c9806507f613141bd815d048208ac0188acb1a0a0e6c68e4241835e350c3318d4084570dec2c9806507f602b426286390ac1057601b8be6815b019404384c50eea00dc2c98019187d00de2c9806507f6131408e80370c56006412f808704b2044c05686610455021e02e8e82806f13142c98037010e15842ae837b02b20bfc335815c810f13142c986650cce021c0ac80ac810f164c1bd815905bd00de2628593006e06bc32c866706f6326c1f58c2e806f13142c980bd06f6021c2ae8c2f006e090205ec0bd1a8e198466540bd8cd6197c6644065898a04746c3806504fa06bc2db8593048e02f412cc66b0cbe33246ec8c9b07de0e5c54d8799194902f612384c5023a361c032827d035e02f42c98c390b6e17143318cc5197e17b42eb8cc30d1a19042da84d5080e104c651424780ca09f461f84c5023a361c032827d035e16dc2c982470cc2332c6ec81130159091e262811d1b0e019413e81af0b6e164c6a38dd90226)) (q (ReplayFast.packedGroup 6 0x121a01ac27103a1007e003800d090d001e23d801d105a016c00f8003000e039c00f4007803e0f7c0df847b003a0d8c0038559007e00d40f580691c3900d61b1801f07be06fc0038559006a007423d803f0112007c1ef882d001a01d4034853b1c3a419c73f836b221a04cc2f3403f892e124c29d400786c60dec00f847b010607bc00386730d99001e006847b003e0dec041803f07be07ac91f801d0d0602f48218007001601bc349403f803e07bc1b1837b0cfa1b3201ac01f08f600341ec8529006a015c01f8083810a4f7c9f090430b7216f430a868280af0f2c1ec8cbb0b3a02a41ef81bf003a20b41c1842707ce156c1c9807514b228dc1248093047500d600f83cb07b20fb41c383df219e0034294853500ee007423d80350b2a3d24377902d0196277488680851db2034401fc01f0a6a06fc23d801d06c613ac1034035803e0f2c1ec83ed070e32ec006859d0a5214d423d801d006a48fc01f80750d2500fe00f83d90a5214d40df847b010e02f49f08682806b02a41ef81bf0706109c2a3855b007e4cec01a403f93ba10bc0b384ca806b290451f83ad07d628f40758a3a803f00d4898801f007e015c119847b01a100fe00f8057046600d423d803f08f636e4282401f80d2020c006801d01160d8c22a801f00ae08cc01a847b0a7630cc8838133234200a404886930b2a19f405a4091803a11ec1b1837b1b724a243284083801a00740458083003e015c119803508f6155c6e280691866024434992f5000e4832048c47b001a165433e829b25de02d2045c0690106007423d853b01160dec02b8233201a19f4349408b837a0d8c22a847b003a105c29785bd25ea4bdc132408380160dec006928b06f6007c00e91291bfe09aa00fc057046600d400e882d08f6020c22a8363014a022c18e8559003e002c6f684690b7216f404886150d2502466dc80470535007e0418455014a11ec1b18233003a20b4045831d0ab2179c01a800d1b8a007c6dc86af1c3635fc1b5401f801a020c22a80a508f60d8c119801d105a022c18e85591b8a024400f8057006a1a4c2ca867d05363c7405a408b814a0034045808306c6115400f8057046600d423d923f0d26165433e88591b2615646e2829b1e7a3bac05acf810412048a052c01d010611ec034853b092e387401a8083003a11ec11980690a761394044801f105a179c1b5836d17aa0294008408989320222052c0350496155400e86f907620db2048c00d0116020c1bd801f00ae08cc01a847b1c56265c34985950cfa041a045c08306c6115400f8233003a20b400681bd0342074c0f4800b001e02042ac847f09ce05ba041c0350466015c0458091003a003442c80a50192385c0f88083079a0a641958114814b022c01a823300ae024442c847b0536265c1a482d2812311ec33b864921b60b4a045c23304f500be6d7829d20e20e1c05381d0803f08cc00f827b003a007c00691a1000a015c1198035105a05d4842847b132e0a6c33b82d2803f00348d08005000e00d400e845506c6022c00f8e6109ce0f3412683190ab1007e0458455003e00348d08057046600d400e882d08f6179c04883cd003a20b418e8005132e14cc283836d041e3d8c24b81e901523a440fe802e812300741b5408b803a11ec103401f801a46840038233006a007423d801f040e0d8c22a801d105a139427885e7063a15642348ded0b8216f431386b9079a0cb4150401f801a468402b8233006a0074416847b0116007c07e8e61066e3a8416985950535007e00691a1000a015c1198035003a007c1978e60803f11ec00682570aa613cc24b82d30b2a19f400f829b04aa1862045c233003a087202bc01d08f63744119882d016e11ec00e86811bce09c476c81e10a3a087201ac89708f60074416803500ae050c31b808b0f0242aa045c091076600d405a81430c6e0074416847b00ae2ccc38a86f501ba022c2914091812200346a8409181220034066847b003a26740758b1f025e2b5405290c31b9a09f41f78b26825f11ec4ce80eb163e00346dc846b165219cc58c84cf0f65024613c812f001a033400e847b1642024420387f481232c840488a4309060f046f3843b16490246974843b012104be097800d019a11ec00e8ad516422c7c861839b148504be00680cd025d09e61198278825f11ec58f846b025e19f45944233803a08ca13ec96708f603ac20b84151b9a292c2de8a4f25ee0fac2978a4c84f311ec00e882d00ae00340668d511485052e128814b08c509de29d802a84b300342d44247801a056a120c5270dae017c6f182cf06d908be117823d967a10843bc422f804e03cc03e804326160b44055846d1f7908ae00680f4840301a400680f502f214ec006828902f2397c0258aa505a2003c08941db801a0d04148823c822f11ec00e811683970074416419788e62d0a0c8c0a9032d02c63d4939e812b02c47ae80950321035e23d85a48163035405884390646035c26c40b181aa10e4154401d816200720e4cbdf17ce0e5c5f0401d803a09040068045099e07240548ae7055a1ffa0cbc99915cd064613b8246827709dc79689d4820f28c405482451f7621848a740e787be161a01ac00d0ffd007600e83e307a5007608382410852072c07a8035034a404c5c980e71ea639ac5e0830b003a04ec48240e781ce146c08381cb01ea) (ReplayFast.packedGroup 6 0x2e1c028800d01e603d498592c081030034040805703022fd2040c12500a200341188bc11dea00ac0428421081600341188bc100a201cc0bd8080810b00341188bc1027a014400884631e9a046c4164081805600440068b5d05f204e2039c09b0055015e008882c808336a40878500803700ac210800d01e6006c00780f1012e02040e1801908c20dd42ac849d0b7616fc2e083170c7a0c1408e401b801a03c4079801b022500de0068c10805700ac30b800d0082015c01b8675258a00ac30b8057006e19ec042800d23d1015e0208085001a0c22020c00d04fe00ae0158087006e0dd402f808500e600440b5819d0082138c847820500ad021e00684b1010b00ac006806909bd01ce015801108ce02ec13b403f99aa065c670403789ee004400c8259010900660438073006e029422c803f12c600340ae8019103e44b47494019801a19ac00c408780e6003401b84590d16207c5234073814a00dc210840b00ce01842848011007e021c028800d105a049433580b705a202c4063808301e201cc01b8459001a1a24149803708b2003402e827280e7254c43280b500e5031e058801106d600fc04380bd801a2fd2058c0b7014a0494008882d006e102c006853f1ab632ec0789021079600440b8800d0162089c5ca40b7814a00fc092866b006e1084008805d016e01dc18a8510816f00444168421081614241b68117021902d650f86dc814b00dc22c800d1841016e27d8e8a807b00fc01e817900e900fe0068c2a807b007c562803d0002016c416403d807e00f429680a51a5e34d410d8ac48147005c41640238046483405140a59bce15a40ee40918012006c155408ba1aa27ba043c6d1001a056c368808b012200341a2807704ee021c34482e3099e0d4405f82cd01f6087c1d885f90bfa244c131833e811321a40448956812700340d7409180ba20b41a286d100ee003405f84ab0b660bcc35383590c7a27cc45d861d05760062045c6d1001a077a044c7690ecd021e305821f017d0216123827681070f7c0af407392a62194860893e80e3118441680690a121b142ac80cf23ce040c18681d7021901ae22882cb00ea01a4015406585360f3414c8391049635dc9764063864e063c1b5405f8002081a02bc073002201c2010d36708720084008807280670d541cc4019995a32c432f8cb28023000402f800d01e600ac26e803308c609445cd801103b604840894011800200ac26e800d00662e6c02f812101e6118c023801100ae005c00c87d106c900ce000805f001a00ac090858b09ba00cc1f3900900ba2652019c0630002003402f802b00660c3c26e802301e64cf49f74063800200ac02cc00d0b0500ce0068155000200ac26e805f001a03cc985813d07a61b440578057068a0074019886f09ee40cc02e835d0ad60e042ba8031232a476c1ee91950e7235740f288968067000402f800d01e600ac26e8033059e2cf422e40338002017c00680f30086015c0158121002e0d940a7801103721172000c01d084a185c0008425001a020a000c42500b2067c0004031802e250a000c001003a08fc212837b1dbe094c11f842500020dec0d484291c262e1c76f82cb12ba3d4c5e080310a96004a018c4e104d22fca000c03100020f7c73f40018002014400b825b03fe1ffc13088968003000400e800d00be01ac30b8169050d00c600e803100be01ac0d4861702d200340ad8017003a2f8c6158c210cd60192018c031003a00cc06783d3003a25dc0668017003a02143ff80790eea018a042c0cd003a05b2019c01d000210a42128617006613b4326854b1c26109400e81c903e603b2019c01d084a0694214801700660214173833f1c32312c2df85b71e1e1ab42d54085803a109430b80170066000459b822118a206644ae4031802e007401983df09fa130459b84f708fa185c53e8220800308fc00085a3080a506a00bc03100ee005c2128429073e00741bd80851f0a021c0cf828c810f0e7c00b8429084a0dec0428f8512ba021c709854b188d021e1cf801708521094018837b010a3e140fb81a6810b005c1bd8425073e007409f849f002e0074212837b04a501660fa81a68063005c02c801d084a00c42434059802e00742128617020a0d7c1b0853f00b23db47f8817f0471016600b801d084a185c08280310ffe01645444031802e109400e808506c204140184085810a005c0068425003a185c0e2808712c60dc41114087835614fc8cb8f0d201d0216006853f002e109400e81a5033603d4079853500fa185c4fd90ba81070074243406f82fe2faa00bc1110b0a14640448017010606b4037853f1f5501be0378085010e0d848a2822c802f01bc0448463001a005a044c551010a07b421980ea810f0f7c28c806f073e06d40d9807701f20d4c0bb804b08c5005e00b84a30ffd0216108806f04a20034169801d00ee0d841af87a10a560f241e589630ffe0b1c063408380de078c298406f842201bc2e8853080df0074308852b0796054c92c8526803300640378361085235ac0938211034501be214812700320c3c1f3829f123a01bc2b5854109ba0d7402e825c80df24744ae8429024e0a7c7e887ff0d760ab4009894310d201bc0da83451bfe0e7436892cf27fe1cea037c019024e10a40c384d680330074214802b0a26006489140578a8200aa01fc02b000e))) (q (q (ReplayFast.packedGroup 6 0xd1471f8350807f001c00e836b06a200fa021c05f004a00741b5836d27b6165c5ea4041804a00741a2900306a100864ae801d004100f600480a9003a20b4034800706da07ec09a912f0f9e1ee41c98ade8077002472e402b86d60d441274025800e00941ef802b0da2047a016c009032100ae01282f7004a0f7c0038053128600b4015801d105a0e74034850900aa0d6437e8956805b00940018868805700240128003005600b401c803d00d2102c01d895d027a051c02087b90012412487987f2808300241ef8160807b039c012403b80d21424012802b000600e400487ef0f7243043f9403980121432016c02b07c600f2015c009003a1eb2012c009019a001c00e802507b201dc27b898d078e0da43ff90f502ae368a012c0250012133c3e240258012111a010c00906d60d440b880c300aa1ffa00dc0090f8100660048069000e007451a836d0b9607ec5fd80db0f9d0056013880a8027033c037401180121ffa006c3cd083636ac1be839125d90026012801500260034008800914dd0046006828b03a900260048015029a0044015801907c6097a004c021005a004c0088009001a03cc07a8a6700fa207c4fd801a805b0174008802b003211648e983e31c16097c70c4021802200ac00683d30042019c02e83e30e4e097c4ba8e191c15008600980110056003407980f514ce0f8440f801ba1a2299200ac0590055004e015800d0b06004c006805101e64cf4012401380a2478c006805101ea00440158013002a102c11e82e0802b003407a802b08c609445cd8da90bb20542009c0130022173c4f5401380220034015867b002a0f4a008c00d002203d4079801b183e29bc02b818303122e1c9858b5c80230494006801b0056004401680f1004a307c222873f184220b401c8bf500260084762924a8043162c020924a802700340158025088a308403080211806002400880c100b62d7407b8012807300ac008800d030a062c5c380c116b900de1ac8942805b0034072802b23d210e4012401b803600ac0068025088629ba00dc02b00a2006c21a80248037003400d802b08161d2c22f401b805600562208024801313dc00684850056006c08e801501260f8c006848500560024041801b023a08640088003069e04d4049882d0d7e0174108802d06ce4f4c0848b5880370034001801b001e002401b811301e900de00684850056110c012401b801a00ac1488015006e1214001801b27be16f47528024806f00340158291069e0f7c0df82cf0ab21a8424e401580ba003410c809300560a441a783df037e0f8c00a8558805b06fc1ef85590022000c015834f026a0034242811d01260a442c480090202469c407845900e100960068039170e009402b802d001a00dc05e4039805a015c012800d0076010c01c8bf4808700ac0338011001a010c1a784b91bf9010e07c802b00ce0184008800d218e38f423385a71c9a37f4166805d06dd00e60068c1f001a062c5ae4037830a307a016c02d001a00dc5e0800d190900de015800d004a00b4231929f08b64dc41f885e1093600342c584cd14f500b6015803b00ce00340168bc10baa0174101402d805a0034237402d805a00345e9402d805a00ec2fb8f05048100b617d8025805a05640128039008600ac039844f08b2019c205800d0d762fd45c38c47282200dc031939c80870034015801908c200442cf8350807300ac22c8039001a0c7a01cc00d004a00ac5fa831108b200de01b802b001a2e1c6428c21282200e45e085e91d8a0fc46238013184e10243a686b0804b0094016802b001a010c5e0924908b24ae2021c025005a010c00680490641018e006858901060852024c02b0816004400684590452012479e89f50b12397a012c02d004a0034015845914dd00960158025001a102c008806300760064033807f02e20cac749407f88c2020c17b84a8807700b40ac40258056102c016804300220034031802501ea00640308067013a11841ba81bb04de040408e82f500750096008802b0816018c2108f5504da0abc0124043805600340e181c1151625e2012c02b103e04740128267148a01fc055402d80560034028808500ae025c01680f301ea0204021845f010e08f40df81e7023a08bc133851e8087003402880f3008603d400886ef014a0094791914d0f4e099c1f28f3a814b00340288c8c8103020405b402d810200345c3800d010a114c02884630486029464685d300560044006802d093612141488170814b0144193800d08a6174c6469145005a3d3453c851f014a155408080bb148a06dc07740a58b5a100a04bc00d07a602140408051001a025c07a80b500a2003407a80f3016e079c0528083004a3232052c01106b60daa04bc097010a020405880b501720294008836b06da01440068327018e32341128a0d0175031e008836d001a280464680bb84ce380205cc02b081601440068b87001a03cc29f801115d102de0068b86816b025c028800d016a14fc16c40b58102021404b86ef001a2e644e4805100561134008836d06d60c9405a8231178102d600682b304ce0a12058c051045502960068b99044a2e5204bc057010a0204028800d08be025c008800d07be164407980f5037202e40af80ab22ce0daa04bc051001a03d45c380878056108459e811d08160034100822e810b00444168081001a) (ReplayFast.packedGroup 6 0x456c38a86f501c1001e1ef889700121ffc004800d08ce001c02285750166003c0058857002a22f4160808d0746457200ac00908ce001c022800b10ae0034368854502e618ac94b400b801e02cc38d800a801f00242338007008a00744a0816510cd0036003801d12c600341df8942801b001c01880090ffe3e0c005c00908ce001c0228868800f000c00380371059001e0038009105a0014233895d0a1e1ffc4a189630592082c01986d10af22462003c0090ffe119c4ae8005105a0154059808a800b0f7c44b4003800644c40124003804a001400e800306da0f8c00388fb043d000e002800307be1202001c005022e002400e800507c6001c2d28025000605c4555800f1646191c324834280070f8c003801d000a169400180150a2d000e001801d000a0f8c00383d301361694005802500424b5c1e6800f1e6a4ccc006845f0c021dac00c40038012000c00e800507c6001c1e9809b00d2169400580252252134c010800f08be25bc70f8d731c2e006c01180d50071006618e8f65061500560048025003a0f3479a933321ae49043478d488017009c012802b07a219d4005802f0f42363400e800506a20dac00a933d088a11049e381cb02ea00a400c402b8012009c0058015008e001421b8e27005500be005801520ce4cf2013c00b002a4cf406b8004802b0024002800b088a10dc2208003004a001c1e986750cf60a6c0268dc123d236bc054400b800a182c003801d004e00ec00a8b230cea002a00ac009000a005400e80270076000c04d840b00421134034860b004a468470b8aab026611fc18e8d730652087c015c00708ed009e0048003003a0054002860d004a001c1e98675004e2c8c88591a11c2e090c0a88431130a0f340154027802a001c1e986751646002400383d30cf6009400e910b2342090c546813b1d5600241dc87ce8033002433d800301522fec3e7867b000e007406d806b0a7900561ef8481000900361a286df017d002e00184cf043e00f2002c009000a007403a800702960024002800707a6162c00e8075004a19d409b82431d0a17cc2fb80d900160f7c29c80e880170024012806500550016004801d00ea0094003805f000a002c0068309034e468474286490f75002e02f801d000e419c2b1400580be119c01284ef1cfe002400e805f09de1abc6dc806900ea009400380150016001402380430a66145a00ac0091b96265c10b84b0801b001c0d382350611000e0048025000e00740de83410006003403a83b7004e091404c81f912e200bc02f8019013e13bc00a838b0082104437c86150af900660048025001a007403a83b7004e09144b88018802b002423384e3002a265a017c007029600bc0d8402780120d048fb8026805f0014003814b015a090c1528db9008e119c27c858c804f002400e800d00ea001c013814b1b96037c13a8034804f002400e800d00ea000c012800700d2017c9f385231c4e009c6dc8e1b1b961abc2778b311afe01241b5857c804f0024006806927ce007403a8019800e0c2200acdc50ab1003e0048025079a00746d4800f15561a54598833a801f36a401283cd003a11e471f85ff056100361a0800d0b420162006c02506820054007800d0b4236a46d58efb0fcd003e0068015004a0074025840f009a10340a68059079a08dc23c400d801200541a08025003a0dac1e6800d009a10340a080a0801b00741b5836d075e009400a8003068216841e6800f0019005600e801506da0ebc0128213004e00bc1a0801901c61d8a007c00906822aac72f816f1c7a0cac14b800f03b209140534015804a005400388fb0426009c00c8053076e0024012801d004e00bc001804f00ae02641a0803f067a0b540944057800606f41d78f471ec6098a029c015004a084c00388fb0ed6273a027c37708f100fe0b78e3d223500be4ae801d0006001c1b5835102e21aec40e8ba4804f00941e680588033005400383d3001200941098059041a006400a800711f60d040de801d00d2009c23c823706da05041d792a6804f00540028027000e0a8c337900c804f001c17240198012009400a800711f6001400e89ab00320dac1a887ff1bb600fc06d82450d7900660048341041a050414c40158012084c4ae801d105a000c012800700ae016c015824308c60f3433d867500ba009c9f78015041a013c8b991890031009e00491a1004e0fe404a401580120094001821300b600ac1e6800700ae118c33a805d0cf6090c00e882d27de018401780fd1c2e00540294061803a20b40128db1025a04641258099130a006202ec009003a2aac72f88591c7a00ba02dc00900ae084c0018341004a0074034805900c2016c72f879300ba0264245405d80120d040a081bd00b901860048025068205040de801d06da0ebc37c405b8012009402c8341028206f400e805b017e01761d787bc80b700744168003003725745c18a69028a015400d405992ba0074416800306d60d440b887a91705015e004821312ba00744168003068206f4012913f0636015c0348141055602440b18e59039e123406287a90df22e0a02bc009000600748858213004a00ac1e680570cea0a744d583872195015e0048003042600ac00e910b06820094003929f19c601b40058515058626ea015c01d0055014e51a836c80a3002415c87cf056e1fba024c025003a)) (q (ReplayFast.packedGroup 4 0x13dc005895c80270024368800f0c560074011802d073a1d64498870d038d000e001878d1175002e00486d10026002c205801e803b0074434402380463e9c016401182e60042016c645002100ae8ad80108053038400840279f0e0042012c71b0021008e4c08010804302cc008401d811e0042001c003127d006e0018914800b00142ac40198006219200bc2c90021004e00283c2801700141c140098026225c005894300120044059801304220eac0be8b2e8017002c009801b0026225c008800b016616041ab8d608017004c44b8011002e002c16485211b21002e0088003002e004c00588291126422c6ae87390329005e00c8942802b4cec0084013802e008400e80130b36152400a802c8027000c0094015800a06fc2cd8e7f07a2091426880ff1e7211d4533801517ca0dec5f1401582f206340c48bdd16ae0bac00a4021855a004200bc0030022001427b82f7037e0f0c1c18bef00f2064c73f8549076a134400785ab01fe007ca0c84af0816005a00ec2f7003a166c0088549015e20b409589431aa621a200ec00300120bdc0a4801280370044001886502ca224a00cc0d30021005e00293a6802b0e14098400f89ee4a5a006c69100f50006000855e8017005c1a64005800a001e0018962800b00243ff8007000a02cc23380a312ba) (q (ReplayFast.packedGroup 3 0x4293862b000a004400c40018002225c003801f0742003c0108051001615fc00f8005002a000c1df8026800f000400486d1000e16cc31588970022007a003c00510f22414423801b00420092000c00500121b4427b8001105a001c00f8017001a00741d180131175007600e801f800a21a200bc0090da237fc0038017120a0e8400ec003001f0024368800e802f0024368839d002e003e00e800e802f1e34468400d800a002c00486d1002e21a41ce89570112042c2b2869d0b6216ac179862b076a246400a88d11d620de40e640058016135400486d1068206f44e7900d2066364400692f90009007631580228017) (ReplayFast.packedGroup 0 0x20bdc44b800b0002028c010800300561c5437a80288007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28685 : (runProg 6 (evenMask 217) (s28685,get4 s28685 0) p28685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h80 h84 h88 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u20 := (R (R (R (R (R Z5416 u60 60) u63 63) u84 84) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s28685 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4910,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R Z6418 u40 40),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),(R (R Z7444 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z227 65),Z5264,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,Z6799,Z1154,Z1154⟩,⟨Z2076,Z7598,Z2076,Z2076⟩,Z2883⟩,⟨⟨(R u65 Z447 65),(R (R Z5597 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,(R Z6975 u88 88),Z1352,Z1352⟩,⟨Z2238,Z7748,Z2238,Z2238⟩,Z3437⟩,⟨⟨Z573,Z6022,Z573,Z573⟩,⟨(R u29 Z1483 29),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5039 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),(R Z6570 u40 40),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1821,Z1821⟩,(R u113 Z2714 113)⟩,⟨⟨Z290,(R (R Z5428 u60 60) u124 124),Z290,Z290⟩,⟨Z1200,Z6832,Z1200,Z1200⟩,⟨Z2150,(R Z7653 u88 88),Z2150,Z2150⟩,(R u126 Z2979 126)⟩,⟨⟨Z498,(R (R Z5662 u63 63) u127 127),Z498,Z498⟩,⟨Z1389,(R (R Z7073 u16 16) u80 80),Z1389,Z1389⟩,⟨(R Z2267 u60 60),Z7784,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3533⟩,⟨⟨Z601,Z6118,Z601,Z601⟩,⟨(R u29 Z1506 29),(R Z7342 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2472,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5114 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1009 20),Z6725,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1852,(R (R Z7481 u16 16) u80 80),Z1852,Z1852⟩,(R u39 Z2790 39)⟩,⟨⟨Z334,(R (R Z5470 u60 60) u124 124),Z334,Z334⟩,⟨Z1217,(R Z6857 u40 40),Z1217,Z1217⟩,⟨Z2178,(R Z7674 u88 88),Z2178,Z2178⟩,(R u126 Z3197 126)⟩,⟨⟨Z517,(R (R Z5749 u63 63) u127 127),Z517,Z517⟩,⟨Z1411,(R Z7117 u88 88),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z7833,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6238,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2515 113),(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,(R (R Z5180 u60 60) u124 124),Z174,Z174⟩,⟨Z1119,Z6772,Z1119,Z1119⟩,⟨Z1868,Z7516,Z1868,Z1868⟩,Z2847⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5538,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1328,(R Z6924 u40 40),Z1328,Z1328⟩,⟨Z2209,(R Z7708 u40 40),Z2209,Z2209⟩,Z3320⟩,⟨⟨Z551,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z551,Z551⟩,⟨Z1451,(R (R Z7196 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2333 45),Z3686⟩,⟨⟨(R Z747 u16 16),(R (R Z6335 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2558 113),(R (R Z4835 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4960,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z6450 u88 88),Z936,Z936⟩,⟨(R Z1789 u33 33),(R (R Z7448 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2649 u60 60)⟩,⟨⟨Z244,(R (R Z5295 u60 60) u124 124),Z244,Z244⟩,⟨Z1167,(R Z6810 u40 40),Z1167,Z1167⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z7635 u40 40) u88 88),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R Z2891 u88 88)⟩,⟨⟨Z471,Z5611,Z471,Z471⟩,⟨Z1356,(R Z7001 u40 40),Z1356,Z1356⟩,⟨Z2242,Z7758,Z2242,Z2242⟩,Z3455⟩,⟨⟨Z580,Z6046,Z580,Z580⟩,⟨(R u93 Z1487 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2433 u103 103) u127 127),Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5051 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z6587,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,(R (R (R Z7466 u16 16) u40 40) u80 80),Z1828,Z1828⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z297 u102 102),Z5438,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1205,Z6841,Z1205,Z1205⟩,⟨Z2158,(R Z7659 u88 88),Z2158,Z2158⟩,(R u126 Z2991 126)⟩,⟨⟨Z502,(R (R Z5702 u60 60) u124 124),Z502,Z502⟩,⟨Z1393,(R (R Z7077 u16 16) u80 80),Z1393,Z1393⟩,⟨Z2273,Z7793,Z2273,Z2273⟩,Z3564⟩,⟨⟨Z611,(R Z6138 u40 40),Z611,Z611⟩,⟨(R u93 Z1529 93),Z7351,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2482,Z4738⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5126 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z6736 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R Z7489 u88 88),Z1856,Z1856⟩,Z2820⟩,⟨⟨(R Z348 u103 103),(R (R Z5496 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1221,Z6864,Z1221,Z1221⟩,⟨Z2183,(R Z7678 u88 88),Z2183,Z2183⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z531,(R (R Z5780 u60 60) u124 124),Z531,Z531⟩,⟨(R u20 Z1415 20),(R Z7148 u40 40),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2315 109),Z3642⟩,⟨⟨(R Z694 u16 16),(R Z6262 u40 40),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2525 49),Z4806⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),Z182,Z182⟩,⟨Z1128,(R (R Z6782 u16 16) u80 80),Z1128,Z1128⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z7533,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,Z2855⟩,⟨⟨Z386,(R (R Z5550 u63 63) u127 127),Z386,Z386⟩,⟨Z1335,(R (R Z6935 u16 16) u80 80),Z1335,Z1335⟩,⟨Z2220,(R Z7733 u40 40),Z2220,Z2220⟩,Z3339⟩,⟨⟨Z557,Z5962,Z557,Z557⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z7229 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2356 109),Z3715⟩,⟨⟨(R Z771 u80 80),(R Z6354 u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2578 49),(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4980,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z983 u81 81) u84 84),(R Z6470 u88 88),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1811,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1811,Z1811⟩,(R (R Z2676 u84 84) u124 124)⟩,⟨⟨(R u38 Z263 38),(R (R Z5306 u63 63) u127 127),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1192,(R Z6819 u88 88),Z1192,Z1192⟩,⟨(R u109 Z2110 109),(R Z7643 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z486,(R (R Z5642 u63 63) u127 127),Z486,Z486⟩,⟨Z1360,Z7017,Z1360,Z1360⟩,⟨Z2247,(R Z7770 u40 40),Z2247,Z2247⟩,Z3462⟩,⟨⟨(R Z588 u16 16),Z6062,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2457 u16 16) u40 40),Z3829⟩⟩,⟨⟨⟨Z88,Z5062,Z88,Z88⟩,⟨(R u20 Z1001 20),(R Z6614 u40 40),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1838,(R (R Z7470 u16 16) u80 80),Z1838,Z1838⟩,Z2764⟩,⟨⟨Z308,(R (R Z5453 u63 63) u127 127),Z308,Z308⟩,⟨Z1209,Z6847,Z1209,Z1209⟩,⟨Z2166,(R (R Z7663 u40 40) u88 88),Z2166,Z2166⟩,(R Z3023 u60 60)⟩,⟨⟨Z506,(R (R Z5735 u60 60) u124 124),Z506,Z506⟩,⟨Z1401,Z7082,Z1401,Z1401⟩,⟨Z2281,(R Z7803 u40 40),Z2281,Z2281⟩,Z3572⟩,⟨⟨Z615,Z6162,Z615,Z615⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7370 u40 40),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R Z2486 u80 80),Z4751⟩⟩,⟨⟨⟨Z141,Z5141,Z141,Z141⟩,⟨Z1095,Z6748,Z1095,Z1095⟩,⟨Z1860,Z7495,Z1860,Z1860⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),Z6880,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z7688,Z2187,Z2187⟩,Z3264⟩,⟨⟨Z542,(R (R Z5842 u63 63) u127 127),Z542,Z542⟩,⟨(R u20 Z1421 20),Z7177,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2321 109),Z3672⟩,⟨⟨(R Z718 u80 80),(R (R Z6298 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2550 113),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5229,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1140,(R (R Z6786 u16 16) u80 80),Z1140,Z1140⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),(R Z7567 u88 88),(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,Z2868⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5574 u60 60) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1342,(R (R Z6940 u16 16) u80 80),Z1342,Z1342⟩,⟨Z2225,Z7737,Z2225,Z2225⟩,Z3392⟩,⟨⟨Z561,(R Z5982 u88 88),Z561,Z561⟩,⟨(R u29 Z1469 29),(R Z7240 u40 40),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2362 109),Z3733⟩,⟨⟨Z776,Z6374,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7434 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2602 113),(R (R Z4858 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5009 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z988 u81 81),(R Z6502 u40 40),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z7457 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨Z281,Z5420,Z281,Z281⟩,⟨(R Z1196 u88 88),(R Z6823 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z7647 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z492,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),Z492,Z492⟩,⟨Z1380,(R (R Z7069 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2255,Z7776,Z2255,Z2255⟩,Z3467⟩,⟨⟨Z594,Z6090,Z594,Z594⟩,⟨(R u29 Z1501 29),(R (R Z7335 u40 40) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2461 u16 16) u40 40),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5096,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),(R (R Z6716 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1848,(R (R Z7475 u16 16) u80 80),Z1848,Z1848⟩,(R u126 Z2775 126)⟩,⟨⟨Z328,Z5460,Z328,Z328⟩,⟨(R u20 Z1213 20),Z6851,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2174,(R Z7669 u88 88),Z2174,Z2174⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z510,(R (R Z5742 u63 63) u127 127),Z510,Z510⟩,⟨Z1407,Z7101,Z1407,Z1407⟩,⟨(R Z2291 u124 124),Z7818,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6182,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R Z7398 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2507 113),(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5156 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1114,Z6757,Z1114,Z1114⟩,⟨Z1864,(R Z7505 u88 88),Z1864,Z1864⟩,Z2841⟩,⟨⟨Z359,(R (R Z5529 u60 60) u124 124),Z359,Z359⟩,⟨Z1307,Z6892,Z1307,Z1307⟩,⟨Z2198,Z7699,Z2198,Z2198⟩,(R u126 Z3306 126)⟩,⟨⟨Z546,(R (R Z5857 u60 60) u124 124),Z546,Z546⟩,⟨(R u20 Z1430 20),(R (R Z7191 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R (R u109 Z2328 109) u125 125),Z3679⟩,⟨⟨Z722,(R (R (R Z6318 u16 16) u40 40) u80 80),Z722,Z722⟩,⟨(R Z1627 u16 16),(R (R Z7419 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2554 113),(R (R Z4823 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5244 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R (R Z6791 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),(R Z7574 u88 88),(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,Z2874⟩,⟨⟨(R u65 Z434 65),(R (R Z5581 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z6947 u88 88),Z1347,Z1347⟩,⟨Z2232,(R Z7742 u40 40),Z2232,Z2232⟩,Z3399⟩,⟨⟨Z565,(R Z5998 u40 40),Z565,Z565⟩,⟨(R u29 Z1474 29),(R Z7257 u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3756⟩,⟨⟨Z927,(R Z6402 u88 88),Z927,Z927⟩,⟨Z1753,(R (R Z7438 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2612 113),(R (R Z4897 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4920 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z932 u81 81) u84 84),Z6422,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R (R Z7445 u16 16) u40 40) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5265 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,Z6800,Z1155,Z1155⟩,⟨(R (R Z2077 u102 102) u103 103),Z7599,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u65 Z452 65),Z5601,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,(R Z6976 u88 88),Z1353,Z1353⟩,⟨Z2239,Z7749,Z2239,Z2239⟩,Z3451⟩,⟨⟨Z574,Z6034,Z574,Z574⟩,⟨(R u93 Z1484 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2409 109),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5041 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),Z6574,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,(R (R (R Z7463 u16 16) u40 40) u80 80),Z1822,Z1822⟩,(R u113 Z2719 113)⟩,⟨⟨Z294,(R (R Z5430 u63 63) u127 127),Z294,Z294⟩,⟨(R u20 Z1202 20),Z6833,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2151,(R Z7654 u88 88),Z2151,Z2151⟩,Z2982⟩,⟨⟨Z499,(R (R Z5692 u63 63) u127 127),Z499,Z499⟩,⟨Z1390,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1390,Z1390⟩,⟨Z2269,Z7785,Z2269,Z2269⟩,Z3534⟩,⟨⟨Z605,(R Z6122 u88 88),Z605,Z605⟩,⟨(R u29 Z1508 29),Z7344,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2473,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R (R Z7484 u16 16) u80 80),Z1853,Z1853⟩,(R u39 Z2797 39)⟩,⟨⟨Z340,Z5490,Z340,Z340⟩,⟨(R u20 Z1218 20),(R Z6859 u40 40),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2179,(R Z7675 u88 88),Z2179,Z2179⟩,(R u126 Z3198 126)⟩,⟨⟨Z518,(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),Z518,Z518⟩,⟨Z1412,(R Z7120 u40 40),Z1412,Z1412⟩,⟨(R u45 (R Z2312 u37 37) 45),Z7836,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6242,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R (R Z5182 u63 63) u127 127),Z176,Z176⟩,⟨Z1120,(R (R Z6779 u16 16) u80 80),Z1120,Z1120⟩,⟨Z1869,Z7522,Z1869,Z1869⟩,Z2849⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5539 u60 60) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1330,(R (R Z6932 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2217,(R Z7709 u40 40),Z2217,Z2217⟩,Z3321⟩,⟨⟨Z554,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z554,Z554⟩,⟨(R Z1460 u84 84),(R (R Z7197 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u45 (R u38 Z2334 38) 45),Z3688⟩,⟨⟨(R Z748 u16 16),(R (R Z6342 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1632 u16 16),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2574,(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4963 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z941 20),(R Z6458 u88 88),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1799,(R (R Z7450 u16 16) u80 80),Z1799,Z1799⟩,Z2660⟩,⟨⟨Z247,(R (R Z5300 u60 60) u124 124),Z247,Z247⟩,⟨Z1172,Z6811,Z1172,Z1172⟩,⟨(R Z2082 u102 102),(R Z7636 u88 88),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R Z2892 u88 88)⟩,⟨⟨Z472,(R (R Z5614 u60 60) u124 124),Z472,Z472⟩,⟨Z1357,(R Z7009 u40 40),Z1357,Z1357⟩,⟨Z2243,Z7759,Z2243,Z2243⟩,Z3456⟩,⟨⟨Z581,Z6050,Z581,Z581⟩,⟨(R u93 Z1489 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2435,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5053 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z6594,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,(R (R (R Z7467 u16 16) u40 40) u80 80),Z1832,Z1832⟩,Z2734⟩,⟨⟨(R Z298 u102 102),(R (R Z5440 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1206 20),Z6842,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2159,(R (R Z7660 u40 40) u88 88),Z2159,Z2159⟩,Z2992⟩,⟨⟨Z503,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),Z503,Z503⟩,⟨Z1394,(R (R Z7078 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2275,(R Z7797 u40 40),Z2275,Z2275⟩,Z3566⟩,⟨⟨(R Z612 u80 80),Z6142,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7354 u40 40),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2483 u80 80),Z4744⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5135 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z6738,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,Z7490,Z1857,Z1857⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R Z349 u103 103),(R (R Z5498 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),Z6869,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,(R Z7681 u88 88),Z2184,Z2184⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z536,(R (R Z5785 u63 63) u127 127),Z536,Z536⟩,⟨Z1416,(R Z7151 u40 40),Z1416,Z1416⟩,(R u109 Z2317 109),Z3644⟩,⟨⟨(R Z695 u16 16),Z6270,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7410 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2528 49),Z4808⟩⟩,⟨⟨⟨Z185,Z5211,Z185,Z185⟩,⟨Z1131,(R (R Z6783 u16 16) u80 80),Z1131,Z1131⟩,⟨(R u38 Z1943 38),Z7536,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2858⟩,⟨⟨Z392,Z5566,Z392,Z392⟩,⟨Z1336,(R (R Z6936 u16 16) u80 80),Z1336,Z1336⟩,⟨Z2222,Z7734,Z2222,Z2222⟩,Z3352⟩,⟨⟨Z558,(R (R Z5970 u16 16) u80 80),Z558,Z558⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z7234 u88 88),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u126 (R u109 Z2358 109) 126),Z3725⟩,⟨⟨(R Z772 u80 80),Z6358,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2579 49),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4988 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z6478 u88 88),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7454 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2677 u84 84)⟩,⟨⟨(R u38 Z267 38),(R (R Z5307 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1193,(R Z6820 u88 88),Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R (R Z7644 u40 40) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z488,(R (R Z5644 u60 60) u124 124),Z488,Z488⟩,⟨Z1368,(R (R Z7038 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2249,(R Z7771 u40 40),Z2249,Z2249⟩,Z3463⟩,⟨⟨(R Z590 u16 16),(R Z6070 u40 40),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),(R Z7320 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2458 u16 16),Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5070 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1002 20),Z6630,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1845,(R (R Z7472 u16 16) u80 80),Z1845,Z1845⟩,(R u126 Z2769 126)⟩,⟨⟨(R u39 Z309 39),Z5454,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1210,(R Z6848 u40 40),Z1210,Z1210⟩,⟨Z2170,(R (R Z7666 u40 40) u88 88),Z2170,Z2170⟩,Z3041⟩,⟨⟨Z507,(R (R Z5737 u63 63) u127 127),Z507,Z507⟩,⟨Z1402,(R Z7083 u88 88),Z1402,Z1402⟩,⟨Z2283,(R Z7804 u40 40),Z2283,Z2283⟩,Z3575⟩,⟨⟨(R Z616 u80 80),Z6167,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),(R Z7371 u40 40),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2487 u80 80),Z4754⟩⟩,⟨⟨⟨Z152,Z5144,Z152,Z152⟩,⟨Z1107,(R (R Z6749 u16 16) u80 80),Z1107,Z1107⟩,⟨Z1861,Z7497,Z1861,Z1861⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z353,(R (R Z5518 u60 60) u124 124),Z353,Z353⟩,⟨(R u93 Z1292 93),Z6885,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,(R Z7689 u40 40),Z2188,Z2188⟩,Z3284⟩,⟨⟨Z543,(R (R Z5847 u60 60) u124 124),Z543,Z543⟩,⟨(R u20 Z1424 20),(R Z7180 u40 40),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2322 109),Z3674⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1604 u127 127),(R (R (R Z7415 u16 16) u40 40) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2551 113),Z4815⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5231,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1142 u88 88),(R (R Z6787 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z7570 u40 40) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2869⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5576 u63 63) u127 127),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1343,(R (R Z6941 u16 16) u80 80),Z1343,Z1343⟩,⟨Z2229,Z7738,Z2229,Z2229⟩,Z3393⟩,⟨⟨Z562,Z5986,Z562,Z562⟩,⟨(R u29 Z1470 29),Z7241,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u126 (R u109 Z2365 109) 126),Z3735⟩,⟨⟨Z883,Z6378,Z883,Z883⟩,⟨Z1712,(R (R Z7435 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2603 113),(R (R Z4886 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5011 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z6518,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7459 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z284,Z5425,Z284,Z284⟩,⟨(R Z1197 u88 88),(R Z6825 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z7648 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z495,Z5653,Z495,Z495⟩,⟨Z1381,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1381,Z1381⟩,⟨Z2257,Z7777,Z2257,Z2257⟩,Z3528⟩,⟨⟨Z595,Z6106,Z595,Z595⟩,⟨(R u29 Z1502 29),(R Z7336 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2466,Z3856⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5099 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1006 20),Z6721,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1849,(R (R Z7476 u16 16) u80 80),Z1849,Z1849⟩,(R u126 Z2778 126)⟩,⟨⟨Z329,(R (R Z5461 u60 60) u124 124),Z329,Z329⟩,⟨(R u20 Z1214 20),Z6852,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2175,(R Z7671 u88 88),Z2175,Z2175⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z511,(R (R Z5744 u60 60) u124 124),Z511,Z511⟩,⟨Z1408,(R (R Z7110 u40 40) u88 88),Z1408,Z1408⟩,⟨(R Z2292 u124 124),Z7821,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3615⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6186 u88 88),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2508 113),(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5174,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1116,(R (R Z6764 u16 16) u80 80),Z1116,Z1116⟩,⟨Z1865,(R Z7506 u88 88),Z1865,Z1865⟩,Z2842⟩,⟨⟨Z365,(R (R Z5531 u63 63) u127 127),Z365,Z365⟩,⟨Z1321,Z6894,Z1321,Z1321⟩,⟨Z2199,Z7703,Z2199,Z2199⟩,Z3310⟩,⟨⟨Z547,(R (R Z5859 u63 63) u127 127),Z547,Z547⟩,⟨Z1440,(R (R Z7192 u16 16) u80 80),Z1440,Z1440⟩,Z2329,Z3680⟩,⟨⟨Z724,(R (R Z6326 u16 16) u80 80),Z724,Z724⟩,⟨Z1628,(R (R Z7421 u16 16) u80 80),Z1628,Z1628⟩,(R u113 Z2555 113),(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z218 u37 37),(R (R Z5246 u63 63) u127 127),(R Z218 u37 37),(R Z218 u37 37)⟩,⟨Z1146,(R (R Z6792 u16 16) u80 80),Z1146,Z1146⟩,⟨Z2073,(R Z7576 u88 88),Z2073,Z2073⟩,Z2877⟩,⟨⟨(R u65 Z440 65),(R (R Z5583 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z6952,Z1348,Z1348⟩,⟨Z2235,(R Z7743 u40 40),Z2235,Z2235⟩,Z3430⟩,⟨⟨Z567,Z6002,Z567,Z567⟩,⟨(R u29 Z1476 29),(R Z7265 u40 40),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2386 45),Z3758⟩,⟨⟨Z928,Z6406,Z928,Z928⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7439 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u113 Z2613 113),(R (R Z4898 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4934 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z6426,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1765,(R (R Z7446 u16 16) u80 80),Z1765,Z1765⟩,Z2628⟩,⟨⟨(R u65 Z233 65),(R (R Z5267 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1157,Z6805,Z1157,Z1157⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z7606 u40 40),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R Z2889 u88 88)⟩,⟨⟨Z455,(R (R Z5605 u60 60) u124 124),Z455,Z455⟩,⟨Z1354,(R Z6984 u40 40),Z1354,Z1354⟩,⟨Z2240,Z7754,Z2240,Z2240⟩,Z3452⟩,⟨⟨Z575,(R (R Z6042 u16 16) u80 80),Z575,Z575⟩,⟨(R u93 Z1485 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2412 109),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),Z6578,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1826,(R (R (R Z7464 u16 16) u40 40) u80 80),Z1826,Z1826⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z295 u102 102),Z5436,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1203,Z6839,Z1203,Z1203⟩,⟨Z2152,(R Z7656 u88 88),Z2152,Z2152⟩,(R u126 Z2989 126)⟩,⟨⟨Z500,(R (R Z5695 u60 60) u124 124),Z500,Z500⟩,⟨Z1391,(R (R Z7075 u16 16) u80 80),Z1391,Z1391⟩,⟨Z2270,Z7786,Z2270,Z2270⟩,Z3542⟩,⟨⟨Z606,Z6126,Z606,Z606⟩,⟨(R u93 Z1527 93),(R Z7345 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2475,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5121,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z6734,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R (R Z7485 u16 16) u80 80),Z1854,Z1854⟩,(R Z2809 u63 63)⟩,⟨⟨Z343,(R (R Z5491 u60 60) u124 124),Z343,Z343⟩,⟨(R u20 Z1219 20),(R Z6862 u40 40),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2180,(R Z7676 u88 88),Z2180,Z2180⟩,(R u126 Z3199 126)⟩,⟨⟨Z519,Z5768,Z519,Z519⟩,⟨Z1413,(R Z7137 u40 40),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z7839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3633⟩,⟨⟨Z671,(R Z6246 u88 88),Z671,Z671⟩,⟨(R u29 Z1567 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2522,Z4799⟩⟩,⟨⟨⟨Z178,(R (R Z5187 u60 60) u124 124),Z178,Z178⟩,⟨Z1121,(R (R Z6780 u16 16) u80 80),Z1121,Z1121⟩,⟨Z1870,Z7525,Z1870,Z1870⟩,Z2851⟩,⟨⟨Z380,(R (R Z5541 u63 63) u127 127),Z380,Z380⟩,⟨Z1332,(R (R Z6933 u16 16) u80 80),Z1332,Z1332⟩,⟨Z2218,(R Z7710 u40 40),Z2218,Z2218⟩,Z3335⟩,⟨⟨Z555,Z5954,Z555,Z555⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z7199 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 Z2336 45),Z3708⟩,⟨⟨Z750,(R (R Z6346 u16 16) u80 80),Z750,Z750⟩,⟨Z1639,(R (R (R Z7427 u16 16) u80 80) u88 88),Z1639,Z1639⟩,(R u49 Z2576 49),Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4965 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R Z6462 u40 40) u88 88),Z979,Z979⟩,⟨Z1800,(R (R Z7451 u16 16) u80 80),Z1800,Z1800⟩,Z2666⟩,⟨⟨Z261,(R (R Z5302 u63 63) u127 127),Z261,Z261⟩,⟨Z1187,Z6812,Z1187,Z1187⟩,⟨Z2083,(R Z7637 u88 88),Z2083,Z2083⟩,(R u49 Z2895 49)⟩,⟨⟨Z475,(R (R Z5635 u60 60) u124 124),Z475,Z475⟩,⟨Z1358,(R Z7011 u40 40),Z1358,Z1358⟩,⟨Z2244,Z7765,Z2244,Z2244⟩,Z3458⟩,⟨⟨Z585,(R Z6054 u88 88),Z585,Z585⟩,⟨(R u93 Z1490 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2441,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),(R Z6602 u40 40),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,(R (R Z7468 u16 16) u80 80),Z1833,Z1833⟩,(R u38 Z2750 38)⟩,⟨⟨(R Z299 u102 102),(R (R Z5442 u63 63) u127 127),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1207 20),Z6843,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2164,(R (R Z7661 u40 40) u88 88),Z2164,Z2164⟩,(R Z2996 u124 124)⟩,⟨⟨Z504,(R (R Z5714 u60 60) u124 124),Z504,Z504⟩,⟨Z1395,(R (R Z7080 u16 16) u80 80),Z1395,Z1395⟩,⟨Z2277,(R Z7799 u40 40),Z2277,Z2277⟩,Z3568⟩,⟨⟨(R Z613 u80 80),Z6146,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R Z7362 u40 40),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2484 u80 80),(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5137 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z6741,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z7492,Z1858,Z1858⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z350 u103 103),(R (R Z5503 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1281 93),Z6870,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,(R Z7684 u88 88),Z2185,Z2185⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z539,(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),Z539,Z539⟩,⟨(R u20 Z1418 20),Z7169,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2318 109),Z3649⟩,⟨⟨Z696,Z6278,Z696,Z696⟩,⟨(R u93 Z1590 93),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2530 49),Z4809⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5219 u60 60) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1138,(R (R Z6784 u16 16) u80 80),Z1138,Z1138⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z7546,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,(R Z2864 u40 40)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5569 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1337,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1337,Z1337⟩,⟨Z2223,Z7735,Z2223,Z2223⟩,Z3359⟩,⟨⟨Z559,Z5974,Z559,Z559⟩,⟨(R (R Z1465 u84 84) u124 124),Z7238,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 Z2359 109),Z3726⟩,⟨⟨(R Z773 u80 80),Z6362,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2586 49),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4999 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6494,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7455 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z275,(R (R Z5309 u63 63) u127 127),Z275,Z275⟩,⟨Z1194,(R (R Z6821 u40 40) u88 88),Z1194,Z1194⟩,⟨(R u109 Z2116 109),(R Z7645 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z489,(R (R Z5647 u60 60) u124 124),Z489,Z489⟩,⟨Z1369,(R Z7060 u40 40),Z1369,Z1369⟩,⟨Z2251,(R Z7772 u40 40),Z2251,Z2251⟩,Z3464⟩,⟨⟨(R Z591 u16 16),Z6078,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),(R Z7324 u40 40),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2459 u16 16) u40 40),Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5072 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1003 20),Z6658,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1846,(R (R Z7473 u16 16) u80 80),Z1846,Z1846⟩,(R u126 Z2771 126)⟩,⟨⟨(R u39 Z310 39),Z5458,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1211,Z6849,Z1211,Z1211⟩,⟨Z2171,(R Z7667 u88 88),Z2171,Z2171⟩,Z3045⟩,⟨⟨Z508,Z5739,Z508,Z508⟩,⟨Z1404,Z7094,Z1404,Z1404⟩,⟨Z2286,(R Z7807 u40 40),Z2286,Z2286⟩,Z3589⟩,⟨⟨(R Z617 u80 80),(R (R Z6174 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7377,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4755⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5145 u60 60) u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1108,Z6753,Z1108,Z1108⟩,⟨Z1862,Z7500,Z1862,Z1862⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z354,(R (R Z5520 u63 63) u127 127),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z7697 u40 40),Z2189,Z2189⟩,(R u126 Z3304 126)⟩,⟨⟨Z544,(R (R Z5849 u63 63) u127 127),Z544,Z544⟩,⟨Z1425,Z7181,Z1425,Z1425⟩,(R u109 Z2324 109),Z3675⟩,⟨⟨(R Z720 u80 80),(R (R Z6306 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R (R Z7416 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2552 113),Z4821⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5232 u60 60) u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1143 u88 88),(R (R Z6788 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u40 40),(R Z7572 u88 88),(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40)⟩,Z2871⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5578 u60 60) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1344,(R (R Z6944 u16 16) u80 80),Z1344,Z1344⟩,⟨Z2230,Z7740,Z2230,Z2230⟩,Z3395⟩,⟨⟨Z563,Z5990,Z563,Z563⟩,⟨(R u29 Z1472 29),Z7242,(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2382,Z3738⟩,⟨⟨(R u20 Z894 20),Z6382,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u38 Z1723 38),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u113 Z2604 113),(R (R Z4891 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z991 20),(R Z6538 u40 40),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,(R (R Z7460 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2708 113)⟩,⟨⟨Z285,Z5426,Z285,Z285⟩,⟨(R Z1198 u88 88),(R Z6828 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u97 97),(R Z7651 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2946⟩,⟨⟨Z496,Z5656,Z496,Z496⟩,⟨Z1383,(R (R Z7071 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2260,Z7782,Z2260,Z2260⟩,Z3530⟩,⟨⟨Z599,(R (R Z6110 u16 16) u80 80),Z599,Z599⟩,⟨(R u29 Z1503 29),(R Z7339 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2467,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5101 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1007 20),Z6722,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1850,(R (R Z7477 u16 16) u80 80),Z1850,Z1850⟩,(R Z2783 u102 102)⟩,⟨⟨Z331,(R (R Z5463 u63 63) u127 127),Z331,Z331⟩,⟨Z1215,Z6855,Z1215,Z1215⟩,⟨Z2176,(R Z7672 u88 88),Z2176,Z2176⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z512,(R (R Z5746 u63 63) u127 127),Z512,Z512⟩,⟨Z1409,(R Z7112 u88 88),Z1409,Z1409⟩,⟨(R Z2294 u124 124),Z7822,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3617⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6210,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z4769⟩⟩,⟨⟨⟨Z163,(R (R Z5175 u60 60) u124 124),Z163,Z163⟩,⟨Z1117,Z6768,Z1117,Z1117⟩,⟨Z1866,(R Z7511 u88 88),Z1866,Z1866⟩,Z2844⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5536,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1322,(R (R Z6902 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2203,(R Z7706 u40 40),Z2203,Z2203⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z548,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z548,Z548⟩,⟨Z1442,(R (R (R Z7194 u16 16) u40 40) u80 80),Z1442,Z1442⟩,(R u45 Z2330 45),Z3682⟩,⟨⟨(R Z745 u16 16),(R (R Z6330 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1629 u16 16),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2556 113),Z4831⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5255 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z6793,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2074,(R Z7577 u88 88),Z2074,Z2074⟩,Z2878⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6953,Z1349,Z1349⟩,⟨Z2236,(R Z7744 u40 40),Z2236,Z2236⟩,Z3433⟩,⟨⟨Z568,Z6006,Z568,Z568⟩,⟨(R u29 Z1477 29),(R Z7266 u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3759⟩,⟨⟨Z929,Z6410,Z929,Z929⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7442 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u113 Z2614 113),(R (R Z4900 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4936 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z934 u81 81),Z6434,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u39 Z1770 39),(R (R Z7447 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u20 Z2647 20)⟩,⟨⟨(R u65 Z239 65),(R (R Z5274 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,Z6807,Z1158,Z1158⟩,⟨(R (R Z2079 u102 102) u103 103),Z7612,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R Z2890 u88 88)⟩,⟨⟨Z459,(R (R Z5607 u63 63) u127 127),Z459,Z459⟩,⟨Z1355,Z6986,Z1355,Z1355⟩,⟨Z2241,Z7755,Z2241,Z2241⟩,Z3454⟩,⟨⟨Z579,(R (R Z6043 u16 16) u80 80),Z579,Z579⟩,⟨(R u93 Z1486 93),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2421 109),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5044 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z6586,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1827,(R (R (R Z7465 u16 16) u40 40) u80 80),Z1827,Z1827⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z296 u102 102),Z5437,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1204,(R Z6840 u40 40),Z1204,Z1204⟩,⟨Z2156,(R Z7658 u88 88),Z2156,Z2156⟩,(R u126 Z2990 126)⟩,⟨⟨Z501,(R (R Z5697 u63 63) u127 127),Z501,Z501⟩,⟨Z1392,(R (R Z7076 u16 16) u80 80),Z1392,Z1392⟩,⟨Z2272,Z7787,Z2272,Z2272⟩,Z3543⟩,⟨⟨Z607,Z6134,Z607,Z607⟩,⟨(R u93 Z1528 93),Z7346,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2478,Z4733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5124 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z6735,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,(R (R Z7486 u16 16) u80 80),Z1855,Z1855⟩,Z2817⟩,⟨⟨Z347,(R (R Z5493 u63 63) u127 127),Z347,Z347⟩,⟨(R u20 Z1220 20),Z6863,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2182,(R Z7677 u88 88),Z2182,Z2182⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z522,(R (R Z5771 u60 60) u124 124),Z522,Z522⟩,⟨Z1414,(R Z7145 u40 40),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z7845,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3641⟩,⟨⟨(R Z693 u16 16),Z6258,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2524 49),Z4802⟩⟩,⟨⟨⟨Z180,(R (R Z5189 u63 63) u127 127),Z180,Z180⟩,⟨Z1127,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z7532,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2853⟩,⟨⟨Z383,(R (R Z5548 u60 60) u124 124),Z383,Z383⟩,⟨Z1333,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1333,Z1333⟩,⟨Z2219,Z7716,Z2219,Z2219⟩,Z3337⟩,⟨⟨Z556,Z5958,Z556,Z556⟩,⟨(R Z1462 u124 124),(R (R Z7200 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 (R u38 Z2338 38) 45),Z3710⟩,⟨⟨Z767,Z6350,Z767,Z767⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2577 49),(R (R Z4846 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4978 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z6466 u88 88),Z980,Z980⟩,⟨Z1801,(R (R Z7452 u16 16) u80 80),Z1801,Z1801⟩,(R Z2675 u124 124)⟩,⟨⟨(R u38 Z262 38),(R (R Z5304 u60 60) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1191,Z6817,Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R Z7641 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z478,(R (R Z5640 u60 60) u124 124),Z478,Z478⟩,⟨Z1359,(R Z7014 u40 40),Z1359,Z1359⟩,⟨Z2246,(R Z7769 u40 40),Z2246,Z2246⟩,Z3460⟩,⟨⟨(R Z586 u16 16),Z6058,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2456 u40 40),Z3827⟩⟩,⟨⟨⟨Z87,Z5058,Z87,Z87⟩,⟨(R u20 Z1000 20),(R Z6606 u40 40),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1834,(R (R Z7469 u16 16) u80 80),Z1834,Z1834⟩,(R u126 Z2762 126)⟩,⟨⟨Z300,(R (R Z5451 u60 60) u124 124),Z300,Z300⟩,⟨(R u20 Z1208 20),Z6844,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2165,(R (R Z7662 u40 40) u88 88),Z2165,Z2165⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z505,Z5734,Z505,Z505⟩,⟨Z1396,(R (R Z7081 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2279,(R Z7802 u40 40),Z2279,Z2279⟩,Z3569⟩,⟨⟨(R Z614 u80 80),Z6155,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),Z7364,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2485 u80 80),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z5138,Z139,Z139⟩,⟨(R Z1091 u81 81),Z6742,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1859,Z7494,Z1859,Z1859⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z351 u103 103),(R (R Z5505 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),Z6873,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,(R Z7687 u88 88),Z2186,Z2186⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z541,(R (R Z5840 u60 60) u124 124),Z541,Z541⟩,⟨Z1419,(R (R Z7173 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2319 109),Z3671⟩,⟨⟨Z714,(R (R Z6294 u16 16) u80 80),Z714,Z714⟩,⟨(R u93 Z1591 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2549 113),(R (R Z4810 u60 60) u124 124)⟩⟩,⟨⟨⟨Z189,(R (R Z5221 u63 63) u127 127),Z189,Z189⟩,⟨Z1139,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1139,Z1139⟩,⟨(R (R u38 (R Z1947 u37 37) 38) u40 40),Z7547,(R (R u38 (R Z1947 u37 37) 38) u40 40),(R (R u38 (R Z1947 u37 37) 38) u40 40)⟩,Z2867⟩,⟨⟨(R Z402 u88 88),(R (R Z5571 u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1341,(R (R Z6939 u16 16) u80 80),Z1341,Z1341⟩,⟨Z2224,Z7736,Z2224,Z2224⟩,Z3363⟩,⟨⟨Z560,Z5978,Z560,Z560⟩,⟨(R u29 Z1468 29),Z7239,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u126 (R u109 Z2361 109) 126),Z3732⟩,⟨⟨(R Z774 u80 80),Z6366,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2587 49),(R (R Z4856 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5005,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6498,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7456 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨Z276,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z276,Z276⟩,⟨(R Z1195 u88 88),(R Z6822 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R Z7646 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z491,(R (R Z5649 u63 63) u127 127),Z491,Z491⟩,⟨Z1370,Z7067,Z1370,Z1370⟩,⟨Z2253,(R Z7775 u40 40),Z2253,Z2253⟩,Z3465⟩,⟨⟨Z593,Z6082,Z593,Z593⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7332 u88 88),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2460 u16 16) u40 40),Z3852⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),Z6714,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1847,(R (R Z7474 u16 16) u80 80),Z1847,Z1847⟩,Z2773⟩,⟨⟨(R u39 Z320 39),Z5459,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1212 20),Z6850,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2172,(R Z7668 u88 88),Z2172,Z2172⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z509,(R (R Z5740 u60 60) u124 124),Z509,Z509⟩,⟨Z1406,(R Z7095 u88 88),Z1406,Z1406⟩,⟨(R Z2289 u124 124),(R Z7808 u40 40),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6178,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7386,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2506 113),Z4761⟩⟩,⟨⟨⟨Z159,(R (R Z5147 u63 63) u127 127),Z159,Z159⟩,⟨Z1111,(R Z6756 u40 40),Z1111,Z1111⟩,⟨Z1863,(R Z7501 u88 88),Z1863,Z1863⟩,Z2840⟩,⟨⟨Z356,Z5526,Z356,Z356⟩,⟨(R Z1304 u81 81),(R Z6889 u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2197,Z7698,Z2197,Z2197⟩,(R u126 Z3305 126)⟩,⟨⟨Z545,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z545,Z545⟩,⟨(R u20 Z1427 20),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2326 109),Z3677⟩,⟨⟨(R Z721 u80 80),(R (R Z6310 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1624,(R (R Z7417 u16 16) u80 80),Z1624,Z1624⟩,(R u113 Z2553 113),Z4822⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5234 u63 63) u127 127),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1144 u88 88),(R (R Z6789 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R Z7573 u88 88),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,Z2872⟩,⟨⟨(R u1 Z408 1),(R (R Z5580 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z6945 u16 16) u80 80),Z1345,Z1345⟩,⟨Z2231,(R Z7741 u40 40),Z2231,Z2231⟩,Z3397⟩,⟨⟨Z564,Z5994,Z564,Z564⟩,⟨(R u29 Z1473 29),(R Z7249 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2383 45),Z3741⟩,⟨⟨Z926,Z6394,Z926,Z926⟩,⟨(R Z1736 u33 33),(R (R Z7437 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2605 113),(R (R Z4895 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5036,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z6546,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,(R (R (R Z7461 u16 16) u40 40) u80 80),Z1820,Z1820⟩,(R u113 Z2713 113)⟩,⟨⟨Z287,Z5427,Z287,Z287⟩,⟨(R Z1199 u88 88),(R Z6831 u40 40),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2138,(R (R Z7652 u40 40) u88 88),Z2138,Z2138⟩,(R u126 Z2978 126)⟩,⟨⟨Z497,(R (R Z5660 u60 60) u124 124),Z497,Z497⟩,⟨Z1388,(R (R Z7072 u16 16) u80 80),Z1388,Z1388⟩,⟨(R Z2266 u60 60),Z7783,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3531⟩,⟨⟨Z600,(R (R Z6111 u16 16) u80 80),Z600,Z600⟩,⟨(R u29 Z1505 29),(R Z7341 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2469,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5112 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1008 20),Z6724,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1851,(R (R Z7478 u16 16) u80 80),Z1851,Z1851⟩,Z2787⟩,⟨⟨Z332,Z5467,Z332,Z332⟩,⟨Z1216,(R Z6856 u40 40),Z1216,Z1216⟩,⟨Z2177,(R Z7673 u88 88),Z2177,Z2177⟩,(R u126 Z3195 126)⟩,⟨⟨Z513,(R (R Z5747 u60 60) u124 124),Z513,Z513⟩,⟨Z1410,(R Z7114 u88 88),Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z7829,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z4773⟩⟩,⟨⟨⟨Z172,(R (R Z5177 u63 63) u127 127),Z172,Z172⟩,⟨Z1118,(R Z6771 u40 40),Z1118,Z1118⟩,⟨Z1867,Z7513,Z1867,Z1867⟩,Z2845⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5537,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1327,Z6906,Z1327,Z1327⟩,⟨Z2204,(R Z7707 u40 40),Z2204,Z2204⟩,Z3319⟩,⟨⟨Z550,(R (R Z5865 u63 63) u127 127),Z550,Z550⟩,⟨Z1445,(R (R Z7195 u16 16) u80 80),Z1445,Z1445⟩,(R u45 (R u38 Z2331 38) 45),Z3684⟩,⟨⟨(R Z746 u16 16),(R (R Z6334 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1630 u16 16),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2557 113),Z4833⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5257 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z6795,Z1148,Z1148⟩,⟨Z2075,Z7582,Z2075,Z2075⟩,Z2880⟩,⟨⟨(R u65 Z446 65),(R (R Z5595 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z6974 u40 40) u88 88),Z1350,Z1350⟩,⟨Z2237,(R Z7747 u40 40),Z2237,Z2237⟩,Z3434⟩,⟨⟨Z569,Z6014,Z569,Z569⟩,⟨(R u29 Z1481 29),(R Z7269 u40 40),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u45 Z2395 45),Z3760⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6414,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7443 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u113 Z2615 113),(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28685 ok28685)
