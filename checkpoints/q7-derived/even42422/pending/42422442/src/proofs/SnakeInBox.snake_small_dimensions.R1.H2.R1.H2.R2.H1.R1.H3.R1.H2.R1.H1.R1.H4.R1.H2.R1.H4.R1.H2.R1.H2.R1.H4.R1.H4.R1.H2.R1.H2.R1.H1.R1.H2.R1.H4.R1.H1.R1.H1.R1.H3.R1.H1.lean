import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s30716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 393248) (lf 57349)) (node (lf 35736342749213) (lf 7822131139562495524888) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 864785691287486508) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 138005219033136) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 7969822193439333613606) (lf 1006739467)) (node (lf 1400875) (lf 756691609286066204) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436235950) (lf 1107960283043069960) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29139004465157) (lf 105564391891008) (lf 134154915053656) (lf 29139004465157)) (node (lf 16308920467) (lf 8855392004271011168284) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 9298239982621621616704) (lf 53332287348761) (lf 53332287348761)) (node (lf 1112522164304265398) (lf 6125057700878335901710) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48930482233365) (lf 1008911880586788928) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543129) (lf 117658348077086) (lf 4362543129) (lf 4362543129)) (node (lf 16980353237) (lf 1130538755527983112) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 134150351650836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3391829) (lf 15570108448) (lf 1335443)) (node (lf 1466531) (lf 9297933715856727310360) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 9298239971626505338924) (lf 106115624304824) (lf 106115624304824)) (node (lf 131957033582820) (lf 15973179502) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11610988677) (lf 878288799225069596) (lf 13959299120) (lf 11610988677)) (node (lf 59926672416805) (lf 864783497901375516) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 138550545711156) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 9076870015751124008968) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 9003083079038570184784) (lf 117110136348821)) (node (lf 134702322573461) (lf 963862689837924382) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509721) (lf 1135030259721961544) (lf 123709622509721) (lf 123709622509721)) (node (lf 729145) (lf 130851414065166) (lf 729145) (lf 729145))) (node (node (lf 119307280507017) (lf 1335368) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495894168) (lf 963865989043896366) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843297) (lf 16845488142) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 1044917583901622294) (lf 3490079) (lf 3490079)))) (node (node (node (lf 738671712145571973) (lf 3342691) (lf 1108016358136594464) (lf 738671712145571973)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 9298023799943902789678) (lf 5973286921) (lf 5973286921)) (node (lf 68726792233005) (lf 6789068426640514777096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 954870333855924252) (lf 1062977062656868400) (lf 11745222795)) (node (lf 1062952877763625100) (lf 7527082315773431414812) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007239381) (lf 116560447045686) (lf 134705007239381) (lf 134705007239381)) (node (lf 1990771) (lf 828739301008605196) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834835) (lf 918841538044854318) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 7822230222052832739358) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608356753915930) (lf 1080980466318344270) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024097) (lf 828743699054985236) (lf 1024097) (lf 1024097))) (node (node (lf 1269907) (lf 14228414548) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 1080969474960392256) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 10403102742) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 7969822184643240591382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 8707691955289546227748) (lf 11208417415)) (node (lf 101716168335525) (lf 1080947480969412632) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 7084369478396991160372) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 74770012176392) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13959790728) (lf 878307491057238046) (lf 9002947957855609290808) (lf 13959790728)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 7896125303430559924288) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 9003056020057410568204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026202252887867526) (lf 1080962877555081268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 8855301933377975222302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 828743699055116308) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 756690509505986584) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1135024765116842070) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 11141341222) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 9076897045045469675542) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 129749620228128) (lf 1106053)) (node (lf 53330676293663) (lf 774711505085366296) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292335) (lf 954857684640268332) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1107986671658254392) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 129753513033766) (lf 13624254603)) (node (lf 11611234443) (lf 7526983236581629083676) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418185) (lf 12080234548) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 118756383326216) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235091) (lf 112161461657676) (lf 134155988795496) (lf 117108257235091)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 1008918473160097864) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986913337) (lf 7969732108252646506510) (lf 7986913337) (lf 7986913337))) (node (node (lf 31338296188937) (lf 1135012670153392192) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107974297) (lf 138549069316126) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353181) (lf 76974068727820) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 8781695095570539806740) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3359063) (lf 16509747232) (lf 872488965)) (node (lf 10773348927598900822020) (lf 7084333434206809341976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953551032) (lf 8264952088618760306734) (lf 12953551032) (lf 12953551032)) (node (lf 131957033582760) (lf 16846340214) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 13758734477) (lf 878296495806578716) (lf 15972810800) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 11275567132) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 666609713886167052) (lf 7584161841) (lf 7584161841))) (node (node (lf 7822230218758660702340) (lf 918841537910636588) (lf 8781695132953935151192) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 6641602572536254922782) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374647448) (lf 1080976068271784012) (lf 119311374647448) (lf 119311374647448)) (node (lf 2056435) (lf 8781695092272004923406) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007061) (lf 1080976073842098252) (lf 119309428007061) (lf 119309428007061)) (node (lf 1007667) (lf 954862088324022324) (lf 1007667) (lf 1007667)) (node (lf 6510223393) (lf 1130534357884059662) (lf 6510223393) (lf 6510223393)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3309929) (lf 7969741127546529169444) (lf 73735)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 11677532206) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 9002677715489687502856) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911371) (lf 1080953531236483100) (lf 1071986461069115440) (lf 96217938911371)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269854716114) (lf 9298239977124063477814) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577880275) (lf 1098955282677366796) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 11678277678) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 819741998432305182) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 1135030259721961550) (lf 2056413) (lf 2056413)) (node (lf 8389402689) (lf 1044916484389994516) (lf 8389402689) (lf 8389402689))) (node (node (lf 51129505521685) (lf 14362894422) (lf 51129505521685) (lf 51129505521685)) (node (lf 2056363) (lf 116559507521608) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 101165472088096) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 114359276273686) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188989884648439812) (lf 3383707) (lf 129753378816036) (lf 1188989884648439812)) (node (lf 128105521160359) (lf 9298077831044803428376) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062963875027697804) (lf 864790089736650804) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298240007368015970476) (lf 972852292208558088) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 9076770962947600744504) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 1080949679992668188) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568621101266) (lf 963875879145553984) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135041812513980596) (lf 8559955861018387841038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 18143619768341) (lf 864791194952532022) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 1134993975838048286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 9298240000213807661152) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 1071938082557001748) (lf 3211529) (lf 3211529))) (node (node (lf 86440483642843358226989070) (lf 702645109585575960) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12685058221) (lf 16912810108) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517)) (node (lf 3178809) (lf 11006148640) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 936849882931986464) (lf 1597573)) (node (lf 53330676293657) (lf 864783497632940056) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 14496784472) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 1008895936929988632) (lf 8781623047872106397734) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 8264852999531353325596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 116560312827956) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 134149546344456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657349) (lf 138549740724348) (lf 134156391448686) (lf 86321931657349)) (node (lf 64324987297813) (lf 138548935098396) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972287513) (lf 123151745400904) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986815065) (lf 9529851918) (lf 7986815065) (lf 7986815065))) (node (node (lf 84628054252200188107210772) (lf 112163272884296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115288703145) (lf 918828893258481708) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 9076897043945958047764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1071971067906097184) (lf 2483134469)) (node (lf 125905692598437) (lf 95667712540696) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912925769) (lf 819750794927980590) (lf 6912925769) (lf 6912925769)) (node (lf 15906726091) (lf 1130534363923857512) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1062963868517138480) (lf 1171471)) (node (lf 130303739125901) (lf 94568469331996) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610133) (lf 1008906378532159542) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107217) (lf 738667307118886924) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17044108140563) (lf 1080958479508570156) (lf 9076870059731589120088) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 9297933719155262193694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 9298113888429124780108) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 6789077440436839301140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684850667668) (lf 116561319460942) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 100066833006646) (lf 1548467) (lf 1548467)) (node (lf 1013431976714764496) (lf 1130531059751780372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 7969732112650693017622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 828752495148138532) (lf 2617434119)) (node (lf 100616656707719) (lf 7896071238244798824472) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 1135002771931119662) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 675614714117668872) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026924173) (lf 13087506460) (lf 127555697705016) (lf 14026924173)) (node (lf 105015105872015) (lf 100066027552796) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653364884) (lf 105558351347776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679221) (lf 118756651761676) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 98966985834548) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 9297978755151535980574) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056415) (lf 16912449614) (lf 2056415) (lf 2056415)) (node (lf 7584096321) (lf 6125057704176870785044) (lf 7584096321) (lf 7584096321))) (node (node (lf 85837127663781805736280076) (lf 15033983072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 1376328) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 114359611818016) (lf 1892515) (lf 1892515)) (node (lf 3309873) (lf 135249997512726) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10268778631) (lf 878288798956634136) (lf 8707836070477622345764) (lf 10268778631)) (node (lf 128104447385737) (lf 7896161310237346398232) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 105565196386356) (lf 7449747535) (lf 7449747535)) (node (lf 62129856700463) (lf 90169080578056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161207443) (lf 10940039198) (lf 127557308317776) (lf 14161207443)) (node (lf 1466419) (lf 7822338307344378200092) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 7896161332227578953792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 738668406630514702) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 13087719478) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772813337) (lf 112160789856286) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369933) (lf 1130494775062216712) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 7969822183543728963604) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572064459407374) (lf 85772107743256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 1269808) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 91262686642208) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1098979471933243424) (lf 1597575)) (node (lf 417827) (lf 6420241640352802766872) (lf 417827) (lf 417827)) (node (lf 4362543137) (lf 8855392013067104190508) (lf 4362543137) (lf 4362543137)) (node (lf 7584161865) (lf 15570264168) (lf 7584161865) (lf 7584161865))) (node (node (lf 11610988683) (lf 1134996726496591896) (lf 1044936275599491120) (lf 11610988683)) (node (lf 59926672416811) (lf 774711505353801756) (lf 59926672416811) (lf 59926672416811)) (node (lf 131956429430988) (lf 9298167918430513791028) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 8781623031379431981064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 878297596391964716) (lf 8781695128555888640080) (lf 117108257235077)) (node (lf 93091568025196665124454420) (lf 819747501761806366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288921) (lf 14227767368) (lf 6510288921) (lf 6510288921)) (node (lf 958553) (lf 8560117990604973473806) (lf 958553) (lf 958553))) (node (node (lf 84122774184073) (lf 123156241842248) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084382990303170461848) (lf 11544100908) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101321431) (lf 85221680873486) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 828744798566613014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 1098997064119549984) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 7527082313574408159256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5973352521) (lf 864786790799114286) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1130538762373087342) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 107212853280796) (lf 1062968266563715120) (lf 9961448981879698046982)) (node (lf 846771849111306380) (lf 9297942725255005323292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308436063486623764) (lf 1008906378532208694) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507124990184) (lf 1062926485121400844) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832447049751) (lf 11544059948) (lf 9076870068527682142312) (lf 47832447049751)) (node (lf 1499191) (lf 7084333437505344225310) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 123158993305676) (lf 778315) (lf 778315)) (node (lf 1139548161054572732) (lf 9002686729286012026900) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 253979) (lf 1597518) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 918839888374759488) (lf 1564851) (lf 1564851)) (node (lf 123709958062288) (lf 85222217875478) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309863) (lf 10066722838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1098968476816900132) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 105563317338136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531386380) (lf 117659421818926) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104396091597) (lf 8707538817509052563464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114358739894408) (lf 878296495940796446) (lf 135252279214136) (lf 114358739894408)) (node (lf 1071952929991475342) (lf 7822284264148849655836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401623) (lf 1135012667535720512) (lf 5973401623) (lf 5973401623)) (node (lf 7852433461) (lf 8707800028486463782924) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782210711) (lf 98966985883700) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 864777995108745246) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 123159530176596) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 8707601874500905631764) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 16107724912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107765) (lf 1376334) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 130852286480416) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 9076770944255903072278) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520453) (lf 783715955561054232) (lf 9003083054849314373668) (lf 11342520453)) (node (lf 1044928033423917192) (lf 117657945423896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 1135006070465953844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268774) (lf 9127198728) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 29139004497941) (lf 95668787241006) (lf 135253889826896) (lf 29139004497941)) (node (lf 12148170899) (lf 1080949679992717340) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 8855401031261475225664) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 9529720846) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346057) (lf 107215269249088) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655833) (lf 8855392005370522796062) (lf 3825655833) (lf 3825655833)) (node (lf 15101305037) (lf 16845438984) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 114359142055956) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 7084261376612771282968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 98967589650476) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 130850138996784) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1071947978161569824) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 114354578391072) (lf 90119)) (node (lf 53328528793629) (lf 8264852997332330070040) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575607) (lf 7527136367765052981292) (lf 12953575607) (lf 12953575607)) (node (lf 974951) (lf 12349300792) (lf 974951) (lf 974951))) (node (node (lf 80396297311661228071944203) (lf 878307490654584856) (lf 114360350015526) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 6420178592157042720796) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 112162266251316) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877742) (lf 101164197019656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 107215269986368) (lf 135254426697816) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 9298113862040845713436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 131954281152576) (lf 5973401673) (lf 5973401673)) (node (lf 974965) (lf 738668407435853838) (lf 974965) (lf 974965))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 123155906297886) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832803997) (lf 698136016963354636) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 8560226080294565445652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3424597) (lf 15838576672) (lf 1597587)) (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 131952938975276) (lf 106115624304824) (lf 106115624304824)) (node (lf 1080992019110461608) (lf 16846274670) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472325) (lf 92369916755996) (lf 14496235568) (lf 13758472325)) (node (lf 59926672416781) (lf 92369446305820) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309199059) (lf 864791188845625398) (lf 16309199059) (lf 16309199059)) (node (lf 7584194609) (lf 8559928838321111941132) (lf 7584194609) (lf 7584194609))) (node (node (lf 6641530511650192507012) (lf 94568939323436) (lf 9076870055333542608976) (lf 6641530511650192507012)) (node (lf 134702859493557) (lf 1080956280149770270) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622493337) (lf 15033172040) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024123) (lf 8560262105793049591822) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007063) (lf 1597512) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845361676440) (lf 11678318638) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321753) (lf 936833944174329870) (lf 6510321753) (lf 6510321753)) (node (lf 3522847) (lf 1062931982679539734) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3178857) (lf 747687701318516772) (lf 1105927)) (node (lf 10847144912193109418018) (lf 7527091320773662916632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028745) (lf 105564793733166) (lf 7047028745) (lf 7047028745)) (node (lf 110016382146554406048989228) (lf 81372987424776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671480967) (lf 963859940924637212) (lf 1071984262045827120) (lf 10671480967)) (node (lf 1433647) (lf 7822230220953321111580) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 8265105215404137693238) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 9395634188) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 95668451000366) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 14227767374) (lf 1827037) (lf 1827037)) (node (lf 1024065) (lf 9932374036) (lf 1024065) (lf 1024065))) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 1135012670488936512) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 16845553686) (lf 1925349) (lf 1925349)) (node (lf 3522861) (lf 8560117995003019984918) (lf 3522861) (lf 3522861)))) (node (node (node (lf 747680011046158471) (lf 3473789) (lf 114360215797796) (lf 747680011046158471)) (node (lf 92919941079177) (lf 1134990677303164952) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 8264961099116549947444) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 828737101985218568) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1204243) (lf 107212987498526) (lf 9076734934150581715000) (lf 1204243)) (node (lf 62126769446959) (lf 85767142047772) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653084887) (lf 8855355995265201438784) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664461493) (lf 9003074034455920082956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551489900678) (lf 1135006073083625524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 105563719991326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 123159664394326) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 936830091722620948) (lf 3547567) (lf 3547567))) (node (node (lf 18144022421519) (lf 6420169582758764707864) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559213) (lf 14362673238) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 16845684774) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 747687700647411744) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 130849266073632) (lf 1138821)) (node (lf 35736342732825) (lf 783718704340123672) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292319) (lf 1008900880974020652) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 954852741401444376) (lf 130853024677926) (lf 13624270987)) (node (lf 15772000427) (lf 711654508266242076) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 7896161325630509187124) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 127552476479496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626131) (lf 116559508168788) (lf 135255500439656) (lf 99516339626131)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 1135019264605519944) (lf 6510288981) (lf 6510288981)) (node (lf 974953) (lf 8560027918612425900046) (lf 974953) (lf 974953))) (node (node (lf 48930482233353) (lf 1135014321366990912) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719529) (lf 783720904437121068) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 10403020812) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 9003056024455457079316) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 972891874627551264) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 783709902878392344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 8855247898978539700270) (lf 1663171) (lf 1663171)) (node (lf 131957033566376) (lf 1130531063778312272) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 95118293049477) (lf 878297595318222876) (lf 16375513136) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 6420241642551826022428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309182611) (lf 105565330604086) (lf 16309182611) (lf 16309182611)) (node (lf 62129454063665) (lf 81373255860236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957683957892) (lf 94568939372588) (lf 9003056061838852423768) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687640) (lf 1135019264605536332) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056427) (lf 9076842997451894620174) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007049) (lf 1135019269370642508) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007659) (lf 1135006073419169844) (lf 1007659) (lf 1007659)) (node (lf 106389051217826615441096736) (lf 828747553519894548) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195173) (lf 738672805482364950) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 8560036937906308562980) (lf 1543626759)) (node (lf 100617059377319) (lf 864774696171208728) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181279307) (lf 112161863598126) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 675614713043927048) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911367) (lf 1080971123422527516) (lf 1108016358136594480) (lf 96217938911367)) (node (lf 25841409253391) (lf 7084369465202851627036) (lf 25841409253391) (lf 25841409253391)) (node (lf 990910679573217428) (lf 131953610063926) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577880243) (lf 101164465455116) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 819754099167117364) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669491) (lf 819741998834958366) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 15033172046) (lf 1810587) (lf 1810587)) (node (lf 925793) (lf 1062930883167911956) (lf 925793) (lf 925793))) (node (node (lf 85835946946058649289785356) (lf 1135030262339436640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150015983770) (lf 117659019165768) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 101163324604448) (lf 1925351) (lf 1925351)) (node (lf 3178801) (lf 118757322850326) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143286557491204) (lf 734172511369134104) (lf 130852890460196) (lf 9740205143286557491204)) (node (lf 128104447402121) (lf 112160387203096) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 1062924286098145288) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 8781695115361749106744) (lf 12013707411)) (node (lf 1369155862660497452) (lf 1134992876326420508) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 999917878962176150) (lf 1008911876090347584) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1135041812513849524) (lf 9002677718788222386190) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 13745439023113) (lf 107214598111286) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 10603790366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 131956428636256) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1098959680723877908) (lf 3293449) (lf 3293449))) (node (node (lf 86441664234464075638292494) (lf 7526974227183351070744) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685058205) (lf 783720898397323308) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 1130537658029604902) (lf 15906709733) (lf 15906709733)) (node (lf 3227961) (lf 1044925280483049504) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 972878680487821344) (lf 1138823)) (node (lf 10625756967207516225560) (lf 92369177870360) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362575921) (lf 9298077842039919706156) (lf 4362575921) (lf 4362575921)) (node (lf 16577781927) (lf 16846094424) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 1008913529116033048) (lf 12348489776) (lf 9887652997285959254020)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 8265105214304626065460) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 135249057988616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339658901) (lf 1376419) (lf 135255903092846) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 774711505488019486) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385241) (lf 639048) (lf 5973385241) (lf 5973385241)) (node (lf 7986815033) (lf 972855590743572494) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252196339615170568) (lf 10939383880) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288703129) (lf 94569274916908) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054863) (lf 1130537656284774412) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 738672804677025814) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 1098992666072973344) (lf 2483200005)) (node (lf 99517145063557) (lf 6715425574329711493144) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468229558850879494) (lf 8264961095818015064110) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 15906726059) (lf 1130538761970434152) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 864780749122306076) (lf 1071971067906097200) (lf 25840603750411)) (node (lf 130304812884133) (lf 7084333436405832597532) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262711230546) (lf 12214403126) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192074449) (lf 76969035431948) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650343447) (lf 1080971124496269356) (lf 9076897081329353392216) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 116561923440716) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 7969669061156398088212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972878684850667656) (lf 123158389325902) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 1080963977402253366) (lf 1548459) (lf 1548459)) (node (lf 1013431976714764496) (lf 1098963531162615828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211559) (lf 747680004737122326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3482023) (lf 11006246948) (lf 188423)) (node (lf 127005875314855) (lf 8265006119719660945432) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 11677581358) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 6789077433839769534472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026924169) (lf 92369916772382) (lf 129754720993336) (lf 14026924169)) (node (lf 131403384938639) (lf 864776895194464284) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716052) (lf 954868679756546112) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8389566549) (lf 127552744914956) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782145171) (lf 107214463893556) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 8265105231896812109908) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 738671705970737172) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 1135039058432458864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 112161460961356) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 114357464334368) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 8781587010278994346006) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11342520455) (lf 92369916723224) (lf 8781623046772594769956) (lf 11342520455)) (node (lf 128105521160329) (lf 8265096191712208519192) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465167) (lf 918833285130944564) (lf 5436465167) (lf 5436465167)) (node (lf 110620845065368920025317422) (lf 8707601867903835865096) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 129756331606096) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8855355975473992138780) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 8855392024062220468288) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 747675606019473422) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188951) (lf 105564055601216) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825655861) (lf 1080950779504345118) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 137997836484616) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 8560117993903508357140) (lf 3195149) (lf 3195149))) (node (node (lf 105014031999119) (lf 756691609017630744) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091037) (lf 7822230229749414133804) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 2056240) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 11140382752) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1107986671322202144) (lf 1204363)) (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 4362477601) (lf 116559775957036) (lf 4362477601) (lf 4362477601)) (node (lf 13282160193960349040712) (lf 16846225512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758472331) (lf 10939990040) (lf 1062950674377408560) (lf 13758472331)) (node (lf 24741897609229) (lf 783718704608559132) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 9076770936559321677832) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136316053) (lf 810742501865848876) (lf 9003056057440805912656) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 864783498035593246) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973286937) (lf 1008923970718318664) (lf 5973286937) (lf 5973286937)) (node (lf 958521) (lf 118756785979406) (lf 958521) (lf 958521))) (node (node (lf 101715094462613) (lf 123158389325896) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992488) (lf 864786797241565230) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 10066591766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1062977062656868384) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 810731501045317656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 7527136368864564609070) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930637) (lf 78074452492296) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105863866925062) (lf 918841536836894748) (lf 1071975465952673840) (lf 9961593105863866925062)) (node (lf 1062952877763674276) (lf 95667980976156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308438262711230484) (lf 1080963973643878454) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507124990160) (lf 6789140486433576091660) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 47832446984199) (lf 13087637548) (lf 9076897090125446414440) (lf 47832446984199)) (node (lf 31339772698647) (lf 783713201815928862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 131955086458956) (lf 1007711) (lf 1007711)) (node (lf 1139548160517701820) (lf 738671705165398036) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 221195) (lf 963886881576763476) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 954868685393788992) (lf 1564843) (lf 1564843)) (node (lf 123709823844560) (lf 82471626866710) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326247) (lf 1044917583901753366) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 101166076067876) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 83568118792216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 123156980039726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 8781325793804024987656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114358739894408) (lf 878297595452440606) (lf 8560226100085774745656) (lf 114358739894408)) (node (lf 1071961176664260750) (lf 7896071240443822080028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667543) (lf 12885491776) (lf 7986667543) (lf 7986667543)) (node (lf 68727329169461) (lf 8781587004781436207116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715326495144419672198) (lf 954862087988478004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 7822284265248361283614) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 9298239993616737894484) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 9002749779680795328532) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 16912769148) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 1135023665605214292) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 11007123492) (lf 1990819) (lf 1990819)) (node (lf 3473717) (lf 8707908120375079010326) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92919001325701) (lf 810737553325326360) (lf 828753594659766310) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 123155503644696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 12080185396) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 1062924286098276360) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190542357) (lf 107214062026798) (lf 127557845188696) (lf 46731190542357)) (node (lf 16308936883) (lf 10469621788) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603545) (lf 9298122889031309770816) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928128694) (lf 1044913185855111182) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48932092846103) (lf 954870336271843392) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 9298113863140357341214) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 1130531058946473992) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 118757188632596) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459918) (lf 711652308840333336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 819749695013699628) (lf 4362592287) (lf 4362592287)) (node (lf 860263) (lf 138004682096688) (lf 860263) (lf 860263)) (node (lf 3375425) (lf 1098969576328445984) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3293511) (lf 118753161773088) (lf 155659)) (node (lf 35736342749209) (lf 8855148807692109463576) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 16845832248) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 89620398800920) (lf 118758396592166) (lf 9597722763)) (node (lf 7181033515) (lf 7084261378811794538524) (lf 7181033515) (lf 7181033515)) (node (lf 62127843434569) (lf 1008905279020580916) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7969822176946659196936) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 11275624520) (lf 129757942218856) (lf 86321931657363)) (node (lf 1482805) (lf 116558702215196) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 138551351017536) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913385) (lf 6789140487533087719438) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945329673) (lf 1080969474624847936) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 9298239963929923944478) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 738675560435449868) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 9002947938064399990804) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 15972810784) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 6641611576436974796824) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953567420) (lf 138550008840236) (lf 12953567420) (lf 12953567420)) (node (lf 1080992019110461608) (lf 16375832692) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11611119757) (lf 107213659275292) (lf 15570108464) (lf 11611119757)) (node (lf 59926403915789) (lf 954855490448949276) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 864791189248278582) (lf 14295916691) (lf 14295916691)) (node (lf 62129722499121) (lf 666609712812425228) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822122132367603810436) (lf 107213927022636) (lf 9076897076931306881104) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 11275583518) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687700) (lf 16107044936) (lf 123159866687700) (lf 123159866687700)) (node (lf 1007723) (lf 8781623034677966864398) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 112163272900684) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 864790095776448564) (lf 516147) (lf 516147)) (node (lf 53332287299617) (lf 1130531059349127182) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 1071939182068498454) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 6789149506826970382372) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 819738700300075032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1008901980485648430) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623227781164) (lf 7969660047360073564168) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 1099005860212703280) (lf 11745222791)) (node (lf 26941189316623) (lf 7896017197248293535772) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771093) (lf 117659958689846) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 936825693676109836) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 107214061289518) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 9297969747952281223198) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 1080981565829988430) (lf 1810643) (lf 1810643)) (node (lf 8389533793) (lf 936830091722489876) (lf 8389533793) (lf 8389533793))) (node (node (lf 1286173) (lf 1008923977362178134) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 12886278208) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130531059885998102) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 8781478923887937257494) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3506557) (lf 118758262374436) (lf 1122313)) (node (lf 128104447402149) (lf 10201137176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298815690) (lf 100067638165556) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298240007368016167084) (lf 9127067656) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 107212987547678) (lf 8560262128882793775160) (lf 1543675923)) (node (lf 62126769446957) (lf 954848888547246108) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 112163071557696) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664330421) (lf 666610812324053006) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 86866653675550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 131955757547606) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 1044916484390125588) (lf 3383707) (lf 3383707))) (node (node (lf 34636696838159) (lf 6715317487938654404632) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559197) (lf 15033761888) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 936839992360697894) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 90163174998048) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 134148203610144) (lf 1204357)) (node (lf 53328528777241) (lf 810740302104395800) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 11543314476) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 13959913552) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 963859940656201752) (lf 134151559610406) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7822131141761518780444) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078771788) (lf 8265096207105371308084) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946225) (lf 129751499767816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670547) (lf 123156577935456) (lf 130857722298476) (lf 117108525670547)) (node (lf 64325255864357) (lf 9298239962830412316700) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332377) (lf 13690830920) (lf 53332287332377) (lf 53332287332377)) (node (lf 974937) (lf 9002749776382260445198) (lf 974937) (lf 974937))) (node (node (lf 48932092911641) (lf 12886237248) (lf 48932092911641) (lf 48932092911641)) (node (lf 106115288719513) (lf 864785697729937452) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 16845471756) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 9076843000750429503508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 1044949469739221024) (lf 2483101701)) (node (lf 99517413531813) (lf 7527055291976643887128) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1071971070926241872) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 810737553593761820) (lf 16509747248) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 7527046286976412385308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8929188018558074372242) (lf 100060793208886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7583965233) (lf 8707529812508821061644) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957885309060) (lf 107213927071788) (lf 9076843038133824847960) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 7527046288075924013086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866671256) (lf 13690847308) (lf 123159866671256) (lf 123159866671256)) (node (lf 2072701) (lf 9076870019049658892302) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 13691543628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 12080971828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123710025179345) (lf 10403086356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 6789140491931134230550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 9002758795676143108132) (lf 2617368583)) (node (lf 96218610196615) (lf 864774696573861912) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 963865983540903982) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 6051207670890045292552) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 1134996726765027356) (lf 114361557975096) (lf 783713206178758790)) (node (lf 61026049777679) (lf 7896026204447548293148) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 138550679928886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8560117989505461846028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 864790095440904244) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 8264961087021922041886) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1135039055815114830) (lf 1827027) (lf 1827027)) (node (lf 925761) (lf 1071938082556870676) (lf 925761) (lf 925761))) (node (node (lf 85837127537679366701088780) (lf 15033172003) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 123156577386568) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1269792) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 127553416003606) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989885655097350) (lf 878287699444989976) (lf 134151425392676) (lf 1188989885655097350)) (node (lf 101716168319113) (lf 1080947480969461784) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472097464460) (lf 8265006135112823734324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 1071931485487104008) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 1080971123556745246) (lf 8781713129760258621496) (lf 14161191059)) (node (lf 1369155863667154990) (lf 10469572636) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108004270019068054) (lf 1080969471202017344) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1103514964915290292) (lf 675618011578810382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 1008906383028650038) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 8855355976573503766558) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 138553498501216) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 101165002326036) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550798358) (lf 8264843990133075312664) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091061) (lf 8855220876281263800364) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 1130538757541249062) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 1062939679260966944) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1044936275599491104) (lf 1204359)) (node (lf 303139) (lf 1008898685709058072) (lf 303139) (lf 303139)) (node (lf 35737953509409) (lf 112161729380396) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365787996326) (lf 15570108443) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9887797121270128132100) (lf 1080953530968047640) (lf 936849882931986480) (lf 9887797121270128132100)) (node (lf 26941055131685) (lf 9297870667660967264284) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948557) (lf 9298122882434240004148) (lf 16174948557) (lf 16174948557)) (node (lf 7584211025) (lf 8781587002582412951560) (lf 7584211025) (lf 7584211025))) (node (node (lf 117108525703317) (lf 1597608) (lf 9076770976141740277840) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 783718704742776862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288969) (lf 1008922871206674504) (lf 6510288969) (lf 6510288969)) (node (lf 7986683961) (lf 1071934784022118414) (lf 7986683961) (lf 7986683961))) (node (node (lf 84628054252200188107210760) (lf 13086867528) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101716973658265) (lf 1080958479844114476) (lf 101716973658265) (lf 101716973658265)) (node (lf 6376054815) (lf 1130538755796418572) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 747680004065984534) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 1044953867785797664) (lf 9463472261)) (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387750406) (lf 9297978763947629002798) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750407) (lf 878307490923020316) (lf 1098992666072973360) (lf 25840603750407)) (node (lf 130303739076749) (lf 783712102304301084) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 9298077847537477845046) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507057856721) (lf 828739301008474124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836387863) (lf 1135001675037114412) (lf 8781713156148537688168) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 6641611579735509680158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007709) (lf 9298122895628379537484) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703836) (lf 8559964871516177481748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972878684850651272) (lf 131954482479182) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 12215189558) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 82471626735638) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227943) (lf 6789149499130388987926) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3252619) (lf 972867685371478052) (lf 319495)) (node (lf 127004935774343) (lf 8855301930079440338968) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285802504266) (lf 8265096203806836424750) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057823949) (lf 82472499068936) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14026907785) (lf 107213659291678) (lf 130854232637496) (lf 14026907785)) (node (lf 855780147877691534) (lf 7527136358968959959068) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1008911876090298432) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 129751768203276) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488007) (lf 918833290969448500) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 864777994706092062) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 9298122900026426048596) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1135039060579942512) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 13691584588) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 138004279394336) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 8560262110191096102934) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92919001325703) (lf 774708756306296856) (lf 9003056033251550101540) (lf 92919001325703)) (node (lf 828755251310133384) (lf 116558433779736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989263) (lf 954862082686779444) (lf 6375989263) (lf 6375989263)) (node (lf 132507192090799) (lf 9002749773083725561864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 94569275613228) (lf 130855843250256) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 9298077833243826683932) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348821) (lf 9298113881832055013440) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 78068547059726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48930482233367) (lf 107215269199936) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953558553) (lf 10603839518) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1130504670667014152) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 8781478922788425629716) (lf 3244301) (lf 3244301))) (node (node (lf 855771350710796430) (lf 6346391613663047041048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 114359611818032) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 936839987327189024) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3342675) (lf 13959299104) (lf 1335435)) (node (lf 1368227) (lf 7084324427007554584600) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 117659287601196) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132506789404841) (lf 15838961772) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112710479093899) (lf 13087473688) (lf 1071957873766367280) (lf 112710479093899)) (node (lf 33538393350181) (lf 810740302372831260) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 9298239976024551850036) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 8781695088973470040072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 878300894926897196) (lf 9076843033735778336848) (lf 99516339626117)) (node (lf 134702591025331) (lf 92369580523550) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509781) (lf 1135024762163740744) (lf 123709622509781) (lf 123709622509781)) (node (lf 860249) (lf 127552879132686) (lf 860249) (lf 860249))) (node (node (lf 119307280507029) (lf 131954482479176) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 95668786495534) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14967038111) (lf 85221681004558) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 936831191234117654) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 1071984262045827104) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416009) (lf 8265006131814288850990) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930605) (lf 5534689829625983565832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105864873598982) (lf 107212853329948) (lf 1098997064119550000) (lf 9961593105864873598982)) (node (lf 1062944631225090188) (lf 7084360458003596869660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771155) (lf 12214452278) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124957392) (lf 8707601870102859120652) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84022336846697872777953286) (lf 864786796906020910) (lf 9003083094431732973676) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 9297942726354516951070) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007699) (lf 138552156323916) (lf 1007699) (lf 1007699)) (node (lf 9335178535360133824700) (lf 747678904554356756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286299) (lf 1008922877850550356) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 963875884648546368) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 828744803063103510) (lf 843877) (lf 843877)) (node (lf 3375405) (lf 1071939182068629526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 7969822192339821985828) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 954846689523990552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285802504204) (lf 131953073193006) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057627309) (lf 9002686722688942260232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13959807116) (lf 810737553727979550) (lf 8707800052675719594040) (lf 13959807116)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 918839882334961728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 9002947933666353479692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7895918115861830975622) (lf 963869287243235380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 7896071241543333707806) (lf 135802505322647) (lf 135802505322647)) (node (lf 1663131) (lf 131955623329876) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 6789149498030877360148) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 16913031292) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107757) (lf 14228455508) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 8781695096670051434518) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11342651529) (lf 878300893584719896) (lf 972868784883105830) (lf 11342651529)) (node (lf 1044936279962468488) (lf 131951596797976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523156041) (lf 7822338320538517733428) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 1071931485487235080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46730922074117) (lf 98967322124340) (lf 129756868477016) (lf 46730922074117)) (node (lf 12282388627) (lf 7896161312436369653788) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 117660629778496) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 1071934784021987342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143619751945) (lf 963875884313002048) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543157) (lf 116558836432926) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1130534357481406472) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 127553281785876) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140077751713934) (lf 7526983234382605828120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 7527091331768779194412) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 138005084799024) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 1107976775717404704) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3342663) (lf 127550328537120) (lf 9518673074317735018500)) (node (lf 53328528793625) (lf 86871619387416) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 843815) (lf 1130531062167699512) (lf 843815) (lf 843815))) (node (node (lf 11476770955) (lf 107212584845336) (lf 127554489745446) (lf 11476770955)) (node (lf 11745468587) (lf 711654507863588892) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 1135006070466002996) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 114358336749576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190675) (lf 13087604808) (lf 130857453863016) (lf 99516071190675)) (node (lf 29140480991253) (lf 8855401011470265925660) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 954875276826345544) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 90169483231246) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846101) (lf 1080971125838446656) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974313) (lf 131951999451166) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832738461) (lf 747682759690207244) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 8560262109091584475156) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3539285) (lf 16375513120) (lf 1089541)) (node (lf 10773348923200854310916) (lf 6715398552731947221016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953567416) (lf 7084360467899201519662) (lf 12953567416) (lf 12953567416)) (node (lf 128108541542568) (lf 16846323828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13758603405) (lf 774708756574732316) (lf 15838576688) (lf 13758603405)) (node (lf 90671650296583557193433100) (lf 963862689703706652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309215443) (lf 7896071254737473241142) (lf 16309215443) (lf 16309215443)) (node (lf 7584161873) (lf 6124985642184786214924) (lf 7584161873) (lf 7584161873))) (node (node (lf 7822230220957885309074) (lf 918828892922937388) (lf 8707908156658962727000) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638552) (lf 16912449608) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072827) (lf 8707908115977032499214) (lf 2072827) (lf 2072827))) (node (node (lf 119307280490633) (lf 954875284275494988) (lf 119307280490633) (lf 119307280490633)) (node (lf 417835) (lf 98967321378868) (lf 417835) (lf 417835)) (node (lf 6510288929) (lf 1071941932995690510) (lf 6510288929) (lf 6510288929)) (node (lf 3244321) (lf 1107967979624333334) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 91270471270436) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 8264961083723387158552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 1135002771931070510) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 8707529810309797806088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745353871) (lf 1008913529384468508) (lf 1108013059601662000) (lf 11745353871)) (node (lf 61026184060967) (lf 9297969746852769595420) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206549) (lf 123157516910646) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 972854491231944716) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 1008913530592428078) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 98966650126366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 14362001486) (lf 1810635) (lf 1810635)) (node (lf 8389533761) (lf 972858889278324756) (lf 8389533761) (lf 8389533761))) (node (node (lf 18143888187405) (lf 14362632278) (lf 18143888187405) (lf 18143888187405)) (node (lf 1400987) (lf 11274928200) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1130538756467507222) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 9076626829067826954262) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1188963496369373188) (lf 3539325) (lf 127554355527716) (lf 1188963496369373188)) (node (lf 101716168335497) (lf 918817892102406168) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769868) (lf 864790089333997620) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8855504637150434525356) (lf 936823494652723208) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422740499) (lf 963877533244899358) (lf 8781623057767711047736) (lf 3422740499)) (node (lf 1369129474381430828) (lf 1008892084880998428) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804250415255) (lf 954868679756595264) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980628) (lf 6051198666989325418510) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 963857187447832606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 138552827412566) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 1062930883168043028) (lf 3178761) (lf 3178761))) (node (node (lf 52228882882575) (lf 7084252369413516525592) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980123837) (lf 16107503728) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 1130531060959739942) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 828752495148040224) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 12348489760) (lf 1335429)) (node (lf 53330676293661) (lf 819747501359153176) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 7822338316140471222316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577847527) (lf 16846028880) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 963877532842246168) (lf 135251071254566) (lf 1155085)) (node (lf 15772016811) (lf 7895918118056491204636) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771784) (lf 9298113875234985246772) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584211049) (lf 130851011411976) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283283) (lf 131952670957680) (lf 135255768875116) (lf 117110136283283)) (node (lf 64325255864341) (lf 131951865233436) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 117653516173384) (lf 5973385289) (lf 5973385289)) (node (lf 974905) (lf 7969741115451901263886) (lf 974905) (lf 974905))) (node (node (lf 48932092846089) (lf 13087801408) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107875993) (lf 94569274867756) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510338127) (lf 1062934733606715404) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1062963868517138464) (lf 1409392645)) (node (lf 95119098552453) (lf 783709903281045528) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839118409) (lf 98967723868206) (lf 5839118409) (lf 5839118409)) (node (lf 16040960235) (lf 1130531064315183192) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 878300893853155356) (lf 1044949469739221040) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 8855211860285916020764) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 963870381587365942) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 9002677717688710758412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 8781713147352444665944) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8855211861385427648542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 8855392030659290234956) (lf 778333) (lf 778333)) (node (lf 8389566573) (lf 675621310113693716) (lf 8389566573) (lf 8389566573))) (node (node (lf 972861642219094152) (lf 13691805772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 864791195288076342) (lf 1564861) (lf 1564861)) (node (lf 123709890961617) (lf 16845537300) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 90170020102166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3285391) (lf 9076545771971115532324) (lf 122887)) (node (lf 127005338443943) (lf 7822284261949826400280) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 1080959575597367342) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 6124994647185017716744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722761) (lf 10940022812) (lf 118759604551736) (lf 9597722761)) (node (lf 91277957943850287122169870) (lf 9297978754052024352796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109332) (lf 918839882200711232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 8707691942095406694412) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 878307492533633076) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8855256897381701435422) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 16107044942) (lf 1827019) (lf 1827019)) (node (lf 794689) (lf 1098959680723746836) (lf 794689) (lf 794689))) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575925) (lf 138549740404808) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 2056224) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 129752439291926) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989885655097348) (lf 734173610880778264) (lf 8560262117887677497380) (lf 1188989885655097348)) (node (lf 128105521160357) (lf 10201186328) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815628) (lf 9298023803242437673012) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 1098953083653980168) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 118761215164496) (lf 12013723795)) (node (lf 1369155863667154988) (lf 918820091125661724) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1108007568621101206) (lf 12885540928) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1135041811574325428) (lf 6051207674188580175886) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48929945346069) (lf 12215148598) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 9298077834343338311710) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 138554572243056) (lf 6241820701) (lf 6241820701)) (node (lf 3490059) (lf 7674674278363839266836) (lf 3490059) (lf 3490059))) (node (node (lf 86441664369572614550798350) (lf 8855139800492854706200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 810742495758942252) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 101163324604464) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 1098968476816801824) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1062950674377408544) (lf 1335431)) (node (lf 319523) (lf 11275534360) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 11543363628) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 15570526312) (lf 1908841) (lf 1908841))) (node (node (lf 10537246859) (lf 1080971123154092056) (lf 972878680487821360) (lf 10537246859)) (node (lf 26941055131661) (lf 86871887822876) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079633) (lf 117659824472116) (lf 16175079633) (lf 16175079633)) (node (lf 7584210993) (lf 8560262102494514708488) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516071190661) (lf 783720904101576748) (lf 8707908152260916215888) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 810740302507048990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287234073) (lf 1135023662652096584) (lf 53332287234073) (lf 53332287234073)) (node (lf 958569) (lf 1107963581577953294) (lf 958569) (lf 958569))) (node (node (lf 84628054252200188107194376) (lf 116561319460936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115288604825) (lf 1135001675372658732) (lf 106115288604825) (lf 106115288604825)) (node (lf 6375989279) (lf 698140415144149006) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 82466593570838) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1062968266563715104) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 810731500642664472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468229559387799558) (lf 100067235512366) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 9224444023324234301610) (lf 1130537662861443182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863667727) (lf 89620667236380) (lf 1107999865461932080) (lf 43433863667727)) (node (lf 130304812884109) (lf 8855220867485170778140) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632852) (lf 112162400469046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 9395503116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447000599) (lf 1135014320024813612) (lf 9003083092232709718120) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 6715398556030482104350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 117661435084876) (lf 778323) (lf 778323)) (node (lf 1139548161054703804) (lf 8707538824106122330132) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 237595) (lf 1335374) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 105564391145536) (lf 2056381) (lf 2056381)) (node (lf 123709958095056) (lf 747682760361295894) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260711) (lf 828744798566744086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1044925280483147812) (lf 9597689991)) (node (lf 100617059360903) (lf 9298023787849274884120) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052440094493458444) (lf 116559910174766) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057823917) (lf 7969669054559328321544) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9530605704) (lf 774708756708950046) (lf 134152767569976) (lf 9530605704)) (node (lf 1071961176664260774) (lf 864776895597117468) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7986683991) (lf 1080969471201968192) (lf 7986683991) (lf 7986683991)) (node (lf 7852564533) (lf 130851279847436) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532423) (lf 918841538447507508) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 7527136360068471586846) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 9298167936022699835476) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 7969732111551181389844) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 16107462768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 123156577386574) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 129752774836256) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 8781623039076013375510) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10268778629) (lf 878296495538143256) (lf 9003074047650059616292) (lf 10268778629)) (node (lf 1044936279962468516) (lf 8265105198911463276568) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449731087) (lf 1008905279020531764) (lf 7449731087) (lf 7449731087)) (node (lf 132507192058031) (lf 91268592222216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004465171) (lf 107213927809068) (lf 134154378182736) (lf 29139004465171)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 116561118134336) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805928259798) (lf 828740400520101902) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301641) (lf 918841539252813888) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 7896161313535881281566) (lf 4362543159) (lf 4362543159)) (node (lf 15101305045) (lf 10402988040) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 9002839851673342902292) (lf 3293453) (lf 3293453))) (node (node (lf 999886538786652302) (lf 6420178589958019465240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 130852286480432) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 972868784883023904) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 14496235552) (lf 1597579)) (node (lf 1400995) (lf 7527046284777389129752) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 123156845821996) (lf 106115624304824) (lf 106115624304824)) (node (lf 132506789388457) (lf 16846258284) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246853) (lf 734173611149213724) (lf 1107986671322202160) (lf 10537246853)) (node (lf 26941055082509) (lf 819747501627588636) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470512451469814947858) (lf 131953475846196) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129722695729) (lf 9003074032256896827400) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670533) (lf 819749701120606252) (lf 9003074071839315427408) (lf 117108525670533)) (node (lf 134702322573477) (lf 92369580572702) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441764505) (lf 14362001480) (lf 119311441764505) (lf 119311441764505)) (node (lf 860217) (lf 129751902421006) (lf 860217) (lf 860217))) (node (node (lf 101715094462601) (lf 138551552344136) (lf 101715094462601) (lf 101715094462601)) (node (lf 833265998702641304) (lf 95668786544686) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123160269340830) (lf 10403037198) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473695) (lf 972859988789952534) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1099005860212703264) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 8855301942174068244526) (lf 7047159881) (lf 7047159881)) (node (lf 62129722466349) (lf 666607513789169672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 954852741669879836) (lf 1108004263508508720) (lf 10671480971)) (node (lf 1062952877763674252) (lf 810733699665920028) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530389) (lf 8265096208204882935862) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506990739664) (lf 9002749775282748817420) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 87421443301523) (lf 878307492130979886) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 95668115193886) (lf 65424767508503) (lf 65424767508503)) (node (lf 679963) (lf 1008922871206674510) (lf 679963) (lf 679963)) (node (lf 1024113) (lf 81367081943060) (lf 1024113) (lf 1024113))) (node (node (lf 1302683) (lf 1135023665269669972) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 1008911880922333248) (lf 2056383) (lf 2056383)) (node (lf 13060808272824844976162) (lf 1130504671606538262) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3391789) (lf 1107967979624464406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 1008889885857742872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 138550143057966) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 738665108095631368) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13959807112) (lf 864780749256523806) (lf 8781587028970692018232) (lf 13959807112)) (node (lf 35737416622125) (lf 8855301932278463594524) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415315) (lf 7822338327135587500096) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 8560262104693537964044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900690) (lf 1008905283517022260) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 8265006123018195828766) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 138552693194836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 9002758786880050085908) (lf 3482023) (lf 3482023))) (node (node (lf 8117414155484147122316) (lf 5829873772398985314328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 1080981569588297814) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 91269867372582) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 9076843001849941131286) (lf 3522869) (lf 3522869)))) (node (node (node (lf 756688309476966532) (lf 819744752580083736) (lf 1107976775717486630) (lf 756688309476966532)) (node (lf 1044936279962452104) (lf 138548666662936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750412365) (lf 8855355988668131672116) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268718) (lf 1098953083654111240) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46732801155093) (lf 100066833752118) (lf 130856380121176) (lf 46732801155093)) (node (lf 16308953267) (lf 8265096193911231774748) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 123158187999296) (lf 6510288983) (lf 6510288983)) (node (lf 135805122822326) (lf 1107963581577822222) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338296188949) (lf 963877535526600768) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825639449) (lf 8265105202209998159902) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 1130537656016338952) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 129752305074196) (lf 3293455) (lf 3293455))) (node (node (lf 18144022470681) (lf 711652309242986520) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228309023) (lf 100067101294636) (lf 4228309023) (lf 4228309023)) (node (lf 909415) (lf 135248185573424) (lf 909415) (lf 909415)) (node (lf 3547567) (lf 101158828245024) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p30716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c04e523d843a48f2939c83b1043217c4105271a2d61072937d1cf0abe03c4256526d81da157a123c217048d48b610b9259059a48b2035c02b030a01aa910c217244149ae2fe922ea4d302242af526787c2109291ec6132479212e3b6884b0c35499634f861a8f6306943d85263897e157a3bcc8590ef149868ee82eaa493068c924524d842e4932428c1a70f6300dc03f46738ce61eec3fc8850827b1ec442c876700cd0016002813c8fdb21a43f683aca4bf0fa419a522f842e48ba92ec6c30ded496e2f5862f0d5e199a92cc5ff08ee10ca269c19900fd133e267854509a5180e02a8602a4af0f8c15c523180aa48c292ac59b0b6d494e9138434a4a302ec3be8802a49f160c0ec524d848a0bb48eed1dd0f61492e31385c50ded1e0642c8780a493139c1ab815ea48f0ca426286ec8c07180c913806f842e01ba922c4a50abd490e2e785d1004949061a1921f2462489e913880490032004000523f8d8e0f2a8f9c54f0b6d097610e825c8c0b006c057406f8c0a47ca036c62f0ccd0006036800100dd48f61aa825ca47718bc33e51b5833646d291cc4ef0cc548de3c7879aa46b0a3c1e5523383aa04aa918c2170c0e091a8e0c60d238148be1628244a45b201491382448c07180c26b8434a457002400a9229898a0ca40944337842e05cc19d813d066e091a913c8370f7148962a78464a447174c34144e589ca13842af5221858e0912277c5d30dcd13b6276854d09dd1e0e1a18782a43f180c26d84348ed720dc3b5521d83420da602c807e86cf0d9c1dc8368a43717b43134783842e1e0a90cc217058a091405c92178f6a1df642a877c909f0034004815a8f6f00240ae47838bfa014412343378f6e213c3c14333866e0ec419952158aee16642d9521397ca1d245f4521182c63d040c2901282c7060c0c78f4682bf058c00a815ea41f38fc73783111cbd1bbe10d803d046d05ee0bd8f47202605b47cf417b8dde3d040bd8f2e8ddf061c0b78f988dd703a4091466d8dde1714375409d803602748aa46698cda170c33447c190a61f0267ac6d50db233d23e1c7ff0f85483614182ce86a31b0c37441fb876a0ebc2cd81fa86970d441a583ca84bf102c206825ea41710241b052098bb60092903c0e902b919ee2e1867aa40b202442f8812a407101c211484b8ff2212a113c21500620a9411350b381d204a2857c62f0cd51bfe8bf86ec8df71bec2e686fe8d0f42c48598687215d48062038424a2cf06fc8b3855ea3f704348fd51ff843a184c12f45bb87660eec21245b98b76150c2dc47f7875a1ffc3fb47e590ae1f928fec6f3149147ee2c1913e83bb06f40ee51f989461b328fbc21f051200928ecc04923b147d68a18397024547ce19e8246a3e3101420f51ef8c0e10ca8f6c055086947ae17b83caa3d3087430885dca3cf1a043b351e581e2138425651e384ce184402d825aa3c301a43d5c7ab10b61da23e7c8550f9d477e30d82450d02210a8eec8590f95476e8ea8818a3b310cc0348801900221643b3482390ae208a8ebc6090c453aae0188eaaa3ab216440051d3842a089a543cad3150e08144f44f3182fa05c40c48f30a3a3182431051cf8e521b142af51cd8dca1ce28e5c0e90249453e205914ea39306e41ff813303d914ce0dc8401016e07ba22ec6e10dba17720fcc1bf03f1116622c853308b9471e26e875d8eba1e728e2ccff0eaf35ac3a38d6c8e77161439d412d8e4e1ce439d86c30be21772093c127001a04b2214c21b007217d4193826d0479109e21483af084d1d5600387570ea9470e31a844e8f13215c3c451c1843a0d4c134825ca37f179411351bd898a149a8ddc2ff079546e617b8362a36f006c0ae51b581d205828d9c287057136a66d48da70abd46c642d87aaa35f03ac1e551ad81d2468e01f832b025102360e1808c8f33468c3cc475f8ebe1e7a8d5c62f0cf146a6309825ca34f087412f51a581d2056a8d1c8691071047e08f810d0049468608481190049467e2e986e8a33b0a1c16d41db8b06076a8cdc57f099546460de9190a3330f9421251978cb60afa3bac8550ee946561f38424a31f06f48c7484d90aa21323efc6c30dcd1d8e3b187dea32715ec417c3ed105b1c9c39d482990d220a240ac78f10751d7e3af88148f7f217c3df475d8eba20b23f3c82f107e1f9a8c5c1bd231546462c3918f87ca07728c6c7d910ae1e428c5c58907e607728c4c62f0cc9461e3ec885710c1461614382d6a307182c31051818bda1ba42e686208c57170437c46298c521704315517f8b9a174c33c517d8b82170c33c48658ec221928bdc60f0df145e61f1841ea2ef0e4c8a05175843e08841e55173850e0afa8b8c3b305ad45be3838705206945b61fb9152a2d71ff43c7c85f0f1d45a611683e90571459e07881f88faf217c3eb5165885610b42af516385e60c5a8b0c4f9093a12da8afc49d09b9457617b915b850e0fa41e55159836e15d40e7515787d6044c89f47658eca20a426e515583ba07641f58128a2a70bcc1a35151871e06ca8a7c1bf028e07e28a6c7a90d0321643d8467f8cfe172c34047c98ec61f223e2c8530f89452e0748024a29306fc0fd44cd894213328a3c7fb228b21a43cc47a1907e1e828a1c39122830f8420f479587d20aea3b0c7610f293b6e76c8ec50d1a3b6a0edc1bd022a076a89fc1bd03b5) (ReplayFast.packedGroup 6 0x49ec40187f108e61694314852b0d0a123a58fc27308e63c2c58f8273208a3fac0b98a5a963f013c7ab8b1f20a12d265a48b67026632ba5a4c137026a2d225b2cd0f026e04d46568bd316c910ce2198f0695c7494c1234433a0c610c405e905710b610cc5718bd31425123e2d0848e886702f442d843120c611cc831905700963f8c0f18a5b086607d442b8407245910ce13b8b67026e48645a4904b20860e2c2fd86ab16aa10cc10891daa0af11cc7854a1394262f2c09a8b1c95c7284c5e5813717612066135807e817b3c1c42d80bd24ca016c135877d903201fa124c3af06d502f642d8ae3086214ac42b8faf208e3fa4303804f20c611cc0f19053058a02f44ff877d10061ed421b813704913ec630586269f5718243134f9383ea102c20682589ea30f9489f4859880e07d22d2c4731f263ec47d485a510b249ea42dc85b1e0d3c2e7d4804d1eae3eaa42dc85b20c601f4626c473178d2f4e20581f4963f0cec90c49ed85f203ca42dc0dd0862418c42d81a71f5e3c1c7f481e313da00d403e807117a611cc58f4bd78c16492a58fcfaf1e0e3fa40f18b1f03ee215c2a6854309a214925e9d21b0b9e17442398b1f03ee215c2a68b1f03ea0ee4079802501362f4c2438bd69863313409c8c309e13182c92e4f0185fa03ca42bc59b03ed1d663ac87b8886310c440cc03501b910c602c90630862206442b807f243a067c82e8f051fce169421c84730b72344242cc62910061a1493f485784e6416a40cc0590862206403f819f20b52066831843110ae206483184731e0d206602c807d1032099c82d48199e023c24829885910313c067f18a5b0b4a060468891df1ea1215e218906320be099c83192411dce415c937843b009e412c30382c50836493240cc8191e163c0435591db23dd206642b848f1032475493b91ef209549de93b92818bf610ca935c04d24d5485e2fe824490af1aac8258607242e215c90c527f8fe2123a82fc43b20bd49be21d8f0aa483415c3559066a0af10ec82b51dba3b6123a90bc04d058a091490b80bc886310c47f45219a3de489c91850498bd618827f5c26b1fc53c2693b8f0920aa3d5c8244fe39de23f8c7f2804f1eaf181c16287bb8f7647ba773c43b1fd510c68318431243a2b8c2dc8bc708e63c242d28bcc95c7216c831443180b20db48318431043a49bc03e80dd15c614ac8ef8f5708e63c0c773841524313d5e1b68a5b02fe3d4c20a842719a12b8e1b68ae323be49040c6817f1ead2b8e57184731e1216940c68a5e95c7265452d8d11031a05fc1068f5715c603a493ec097004949be218826b24cb418c4f6c43b20cd10c61b6805920c610c403e89ed0a56477c7a8817f2483296c2398f031eab10547aa4f51a4ee3d4c7738f5124f6181c16287baa45b296c66882111a2127b683189ed20c948a68bf86f6a43305fc7aac427149529b68be91d088630db4831805900fa49dc21c90650a56477c5368685084e10c47818ee7082a05fc526842f14a110c62399053082a2934674817f08623d44162924c94db3c1c239905314da05fc7aa4a6d8d5a29b28efc0e9240e05848e6c40b237f166c8a4516d8c1246aa8aac57d07d607724f6c5a5031a16e452f48698afa07623ddc8070f76091242fc61104b5216e21c906490b31684295485783c20ce40af485594a6280c10089ec90a7459493743378bfa0cda420c04d243120fe0de9154906f17f48ef48338bc2499212fc1bf04bd20c62ff922c904b06a4914481d808e48ba40dc0552481203e10a91be82c706240b1480d8e4e47320e7c1b7039d07a60dc81e883df06e40f747318e461cc2115c2150455089610a82248453085411441d1836e07420e9c1b703a5072e0db81ca839b06dc0e647ff86de45b20f8c1b903e107b60dc81ec83d706e40f54249842e0922122c2170489090e10b82428f471ffc3d147978ffe1e5a041c83f0105202641f88248ff320fc407478b907e1e2a3adc7f90eb51db63fc876c8eb320dc3ac4805906e20123bfc8370efd1dde41b87768feb214c40647d990ae1f623a9c85f0ea51fce42f88088fdf21a43f747e190d21f823f8c85510351e9e42a87a68ee7216c3b942f590b20bd2003c859000d16fe42085be8a8320cc2a047ef9062150224fc81d093d0eb63fa83ac8fa71fc41d6476f8fe60eb23a9c7ef07590bd63e982f481071dbc04140078ea6001a3acc759000d1d6e3ad8006a4f7181c02a84730865493e0de924ea4b3013c92c522b835248aa90ac51d2429478e10e91e2a3f31ca48fc42278bce089a8f2c42d23c947be02a91ee9d5700cc75551c38856470a39dc7270e7514ce2cb8532a2f310148bc40f3838203ca366c7290d990a4610f829084b7087412d444f8856113a0ebc1bd03ad07660de81d883bf06f40ef423f843608fa11ec21b047908e610d82388477086c11d4259843a096231bc72b0c6d1ce639387388e6f1c9c39b47358e4e1cd2181c221060512b621684ac846f086c11b41f7837e07da0fec1bf03f907d60df81f48e7b1c9c39e51a980c246a28e0c061238149de02780551e010b0609f8024857b0af41d982c0906b15041d69277106949e63178662a2bb10248ae5277907e1fd291ec05b04ce48f23ddc7f90f7549d62a284e886930d241e551df842e0b1c34991dea35308741af91a884bf087412f81f4813b)) (q (ReplayFast.packedGroup 6 0x349c63d8d1f0daa4cee3798fe0a673348c1038a64a66f0b3c3e3c7a10f8d4cd61b68426a6674ca443281d2a53f15dc94f53318722109a997c5f50be61cf28c8c0a7232114fe18b87d50fba1fb4404853f096d4cb628584b6a6570a0c17082aaa65319042b88730a64f0fcc416532587e6076a991c63910594c861c78274a63f112422d531d8a524c6e2cc85b6a63317c403653178b6e16e42cc9315898a14a2989c4970b6d4c4612b920a8c97195c32585dca61f01dc0704a4b94962daa986c3e308494c2e1c5841ea61308b417c832c95d30e4c2134a4b94962ba466d530787de02940eb8105022201c403e91f725d14b3e1f892cea57b028495e5305845a0cb2981c60d0c414af604c802495d708b413a4ae984022bac5258ad315d20fc495e4aeb95ce2baa96ec763104d2bae104820125b92ba63a1874d15d64b3c57453018af61ce297fc44908a94bf61ff859502721bcc0f8834725f71f943ce52f3849a4bca97cc57d227d2b9e1f78ae6a587088c96152f7894a03ca97ac25725e7031416a52f18b3216d2977c797104d4bb624b85b8a57b1d0c5754ae78afa4a32569d2bd15a6082457352dda5ba462c975c7431a4125d64ba820913354ba605281d7057e0ae408892e494974b8c52552e78b2e02dc0f852e58be608f2971c427072e2f42970c3e325694b7e052918aa5bb029457352db8b7212be24b84aea5b3166429085b4a5af112423c52d582360cc2943c5c5250d4b4e36986d518e94b4602b80cc9497292c53252cf8af64b2632d882c9497059c10281ff040e4b2452552cd81ba038415c8057252f09b494b52cb8cba02a415f4a87865219b2525ca4b150e15f466a52c99a462bb4052925896ab100c2124a87950e4a345254a8787c60fbc525ca871496082c10089fa9497292c0ff8b54a57f166c8a752bd8406080466a52bb87ce4ad2953c40d254d4a5630786f6895f12bc6ae92bf257512be25792bf252a218c1f1849308f64af46b752c7a39e1bb295fd2950af635ba94ac86307c64a5496385610aee15f4213842506da0eec95f8c9f161e332c6ae82f307b21b6c08183170fba1f643b0886103a61cc40478639057d4b1e95f886307c64a343969201193e2c3c6928d4f170e10bc6b28599253e16d46ae866d0a421b54081812714fa07fc7a7529ba53611e2962c0f9039d461e8c38316a587023c15e52c1824244fa431c863257f109c1c88be6961b190458652bd8e7220b43678639257216642da84f30a42353c69d8d5d14fa11242b584551016208c25d80f501f644fc58748638926218c2bd83e70e7220b42f886670ba61bb495dd29f2573353c692842f1ac94ade27b9102a56b101421252b3897a157a431c49310c634ea958c57d1ea1218e4318d6ea55b132c2a685b490c7353c6118c9f07ba19042b8844908f64ab436a873110c61fd422d8091161d4abe17987eca55b0f74320857108f615f41f281dd011e116c3fa88630daa1cc294fc599253d4aae1ea856b01224aa608181d2a54f031c8df52a58a464a8e2bb85b4a5430e5c213529f8a3a16d294ec0c705b54a6e3af81f08f931f2440b52998fea1e4a94bc03900fd4a56213838b17cd4a4e791903503c63f52948c44f0abd4a3e43187f508b54a3605281dca5171e3c3c35289a03e071c7bd52878ba6198a942c40322830e148a05283807e08da93fd26f084d49de12582d4a4df0e2c31452638bde08e292cc57d231d494e2be81dc8563100c1584e4f809201540298e4ea40f06649035251807208ea925c67d0b8618828a5c05d229549063038244a3c347847d4430381d60c0a919c29305cd3bbe02f8eeea34713148d147c58b3a07e23b7c2cf0f8a1dba571c4d506722b8a42fc05f10bd48b62e986ec8f7b1fb43de82aaa45300f411d47e78fce13723d5c5e90622019c3d58228a0b700fc82d52218b3a4522363c6c70605486601d9232800b078c00251ef80c20d4c12e51df807e17d4195823ca3b717947d451d98112470a8ebc7cf05d50a4614883caa0bf174c2e186eca0bb00a4034484b909601a2000c8490ed600022a0c7f50a813c0e1328f02a0b709bc2f783250479415e17b8364a09715ec41650458bfe11c48ec504380b601fa7f5c6ab0876186a7f1c41503c62c6a7d7c6b30c413ea6018829f23a5211601c827124391e062fa823c8ef30bdc20483648ee302a4234414382361332072c14301e502e602c819f00fd012e8d888450c35001e040829f0062012c10a80e5038e024c0038770800b012c3bc8781000a02e27abc57709963d562a685b29e1709cc03f4f078c0e4882782c04d058a17f49264f038c1a17bc12e825b047a457411d4ef1807208da237c7e3068d01ae023806a88d311a42a3846e8f77181c02a82c708e21eea777c2d31a1f18448d3485f85a6217a657c40b06c9130e261926285630e3420f4087856218cc0434cad880610825e9c04f24b20b249284b6785ee0cb25b2c61304b52c7e2e58662810f021c148485b8c1e48a2401c54d09951df68be91d68b4b15ec39a448f87660772219c577099510c62bc8464817b10c442d80bd0866016c2478eef0efa099c7818f051de205cc7aa448f8862216c05e88031f5d043e08780f288673c1c05e885b0862418c23984330b4a3ea2219d06310b610c405e8433163e123c401d06308e616965b28a5a891f) (ReplayFast.packedGroup 6 0x376a419c00105861e8c0138833125a376c2f391d30f5a1f3c175868d1c4120ce1e383bd00020b5c3d1803f0586009c0df80491c421a346c582a305d61f443b580671b5a059c0b581831b82380c1a9884e8003000440bc1c3037e190e06680d68bf3011c78340018f460004710892d102e36142f3868d0c5a009c8e987ad109a1f3c321892301a617e46c1481780023884346862d125a376c2f382270f5a21343e78643124617e40698d9e8bf30b2417540019c421e8c01c83b5078e0afc0008d8b054635dc2fc8de104b6183470b8443171d17e61638b8a80031a3401f80391b160a8c6bb8dad000237841638601008e0bac8ee8244800309841328e031c2e060c2fc8443000220ca3d1cdf10f46205c70e47a3876a0f1c15f89310386070410d80250b8e08fc40781bd077a06fc46c88a90f46375c8a1820112411e8e1da83c7057e070c0e08931043600946f882230f460ef448c82d7125d24c63d183b5078e0afc0e083bd038637c4496893105ae087449d8024926324b4497c917038606fc06681c1038624ac10e9383004924b6496937f1b1d24b614f82a31bb924ae49582c9058a37a2495c55d0aa6152c2ac8d9b058e36a2493c1c3037e03323d1c7a31be1203e0e081c3101d1e8e70e87a3102f0a8c6c5480f8476086c2e380248f470ed41e382bf101e38742a5855d08da4e04493892308f602c433781c1037a0ef40e181bf11ae24ac10d80250b8e24b446c88a911ee08fc2cb8449228611e4490881707f608043d181ee925707040e1892b004a23dc4978278925723d413c86b30d4624c2493c1c10386249c4948024924738342298d8a91af07040de81c3037e034c46b8025125a24a446c88a911ee249403e847d270a21da46bc1bd037e24ac46b88a7124e23d4491807d08fa21d49c2c1ff1ba14e061e381c1077a070c0df82d5122e4e0c012892b2702235a9c1c1bf125a23649c0c0b71b3d203e0e081c3043a009470e854b0aba11b448c82a11252362c150803108a638344078e17125f1acc3518932901f0a8434f880f12661eb424b87cf125e1d3c17749198b8e362c1518ddb0476098c1328d771c2e110c49249178382070c48c891700494dfe1508d84a6fb04d40f5480d8b020fb44064239864e08e29bdc09103a14dbe125838f04f9192632486550bb94d9e2b492c4a693462c01d92eaa64f05440ab8024a6470cac4b952f38aca4c7a947c6530c8e1772688c6df0dc61772684c40b0b3a05640fc4cd38b9a17043764cb18816051c0fa4c458b3a05240fb4c0b8b3a05240fc4bcd881605540fa47638b222d8a036c6b100d9044e5b58763040a044c532431b85420c6a569c24b05b1292e318844e9333092c1d1497580e6037a431c49d09f612da3b1c86319b50ab62b8928f2651044e4318b6b14961d8c4ba8ad3055a082468881131332462c9b8866c9333302c0898c770d9e266404780a7012e027c68489730e8634842c483f325d6076c07a81051a2a00942b58bcd00e21d0c690837d07a20c6465882f3062e1f6c3e087f5264633446698c45018a037a975c58926cd044e1f58113227e16249754d11855a2b4c1048bb725d5334e23d8d1099a30f4416f937a98cf0ecc1d792f2976f1624408c3f30e710ab656982ad199e029c4088495176e300603e80e090232b4c66a80a723164df466c42ad95a6300440882ad0c72190466c8c398b124c9a4b9c5f5047d20461ee83d519b2319c3e1c58926dd0ab666a856512e63004569897526fe33642c483f323164d9c9b781db011e025c04f80f5020a319c669802519a211fc224845b101620443fc87d910461f0c15687390d9e4cb2156c071037214f49a482ad04462edc18c8ca307fe0bcc1d6831705060db461c83a7849a09d218cc38f04a209d2156c2ad074e0c629bfc74119a94df63a28cd685bb11fc66842d985ba0eec16c5371822a493a9a2c3eb26891d8e4318b6b26e21d8a9bdc28305554de632c84648ec7218c3b18cdaa6db12743f7536584960d9a413c57d0b6d1d8e5258b6b15da15f49b2935d26e606e420c8c0d18f6347c1e8859526c20fcc9b3936d03b603d46868d190ad61b6424e84f9096e207c4138763062e0ea43f784491a254d9624b9364a6ef029c23353758bde08fa9b9c57d22ad4dc61008cdaa6df044c9b3536d95da4dae053918aa6d34d9466d536787e644fa9b2c74d1a494d8e66d93618e86349a9afc0a703b11e7e3fa879e9fc304e47f0535d8b3214842d9535b8daa1b6468b535985e64bf29abc38d084d4d563a08d26a6a71b6c18b5351895203ca9a7c3e705614d361f3882c90c74b8c4314fdb80be0962793cfdb03c63c9a9a5c5230b714d263678738a68f1d2c69153458226075a94dc5f304751f2620086710b2e112405b929a859f02dc16787c908f14d0e2029176a6730f6c95586db0f2e219c99452598e7220b4916c5f1245a199a431d33914962dac4318a65040e496298bc24d04ae0e7a92ccd2307ca15f489f9259181a4c5c9a0c73f1a4d4c5e3428739256a4c5c689867f1892034433880b705c23c52688c45b0892344299fc29506254ce699c8b6aa67b0f8495a486396d6218c99ccaed03fe2992431ca6514962dac99c83e50afa44fc99e8739262e125c431533d9a4a0f942be913f092e10942dc85b708061664294815f1692048426286fb1966))) (q (q (ReplayFast.packedGroup 6 0x6f40e180291bb6118c4a0446d8bfe181c6f442419be2387448b824108da194401381bf0c8a044c6e890451bb1250e107820913bd1d9e10189e68c8b183432246518c1a1914187446d922e0904306846d1c3909066f08e1d122e251c4a188170482009c00489270ca2368c3dd8da68ca3011c12080690ece1a048ea927b0ca1250e00480010bd6250a4a3c009000217ac18789438d6a118c32285cb0142199a48bc9171261250615a80ae903b181c40e49178886385a481c6011e0e09141668d9c91b700f446d48f780ae235246dc5f3056a08ea46ac0cf000120d6166847718622cea0f3c009006a00020f2c1e503ce20d2455d14d23a522a601d80ae914b22945ac81ff14992296105820113fd1dde00480cc8bc3178430d476980be0332328cdf51c5a3c1c6f245e582e204f2235cbc7173a02dc58e4325910207fc46f42eb858e4984783423185461a7c1754095907216aa025c6b50c450006000876900960c946f883c7076a06f41de81bf0bca025415c8231045e1974328821b04c6212c45485dd1b9a034c23540958bca00043b4804b064a37c40e081c3012a086c01c8263004a212c6e683c7037a0ef40df80d3092a11ae24982d5247624ac4a388ab0406236a04ac5e51b1637c4228876900960c946ed8beb01a600c41e383bd1b3e02543bb87af23b6385c13582d51bc20b1423545e58ed20c9403c85e4901f385c21f8e108bcb07040e185e50b8e172401245e59b16070c0e085e5004a00043b4804b064a37c41da83bd101e01b4452826704c610845f58833124122961e381bd077a0b5c069892b1156245c0488940901f070c0e085e5004a212c000876900960c946f883c7076a0ef415c82631bc2203c16b8e2101a60b1c6cf84771289203e1e383bd0d62034c16a923a8bcb00043b4804b1be20f1c1da83bd0436087415c806d05ae034c4958beb122d0c966f883c7076a0c9410d82b917d623d2192c7691be20f1c1da832500720ae46e68beb037a06fc5898a9903fe01dc50443258386070401285c70ed206f41de81bf114a2354192823d00fe45dc48182011b990c966f883c7076a0ae45f588f6809738343b483251be2362c407826b04c6385c355843b1bb617ec8ed85e50095203e192880f10be0372407c55d0ed20c942a5821d08ce250c40783b5078e098c15c800100f230425c9d1db11cb475c3d6480f9c1a1da4192821d000207040e1880f0be600e411e884b004a097494281bd037e304c6e688bd11ca08044bc480f9be21da440783c7076a0ae45c98c1388e23882608c1c1038600942e385d50d7a199a407c29317d600e44074beb9826362a4a1c3250c1a1da4135800111af17ac31348338836105c6e4446b922e01e45c543259c1a1da46f883c703820ef40e188d708d60b541928d871b0611cc1628b9f128601e40124325877a0f1c23582d5076a0c9415c8e0d1be2376c6cf8de1053e11cc1628bea88d73834493846b126210ec70b446b800217ac419846a924f0f1c1de892691af362c60883b5078e0c9415c855d0a96119c00887691be2235c609c29f1bb530461e38e0d1be20ef416a8c111bc20b146cf4c11928a11cc6cf43258ed237c400083251b15248e44988c703fe23aa192c1c30382086c01c80250be600e40de8dcd124609b411e83251b5a071c45249239b9a0ed40de83bd037e107c70184151206238445a807d03fe248a47bc1c1038623d447b8024972b0e5413a48178bd61abc8e847698ed2038209ec047027a3c1a3b4c769102e385a493c2d7124d00a60148d8a902f2e5400086b50bd60f1c1de881726060b5a5fec26f0c512f4e8cf8664972b0004358916d17292e5e2208e10972b1da470b4b91807e4c8a3b4c931088635da033c76900cd24c60df8930971f174c335493182263732497c08108ee2f4a21ac049086924b631791e8924706f40df886d10e208044414919846a0ae2454c1c103861764904484d91d208044c0484b8382070c9214833878e0ef40e181bf0c12183416b80cc8f47172c33546458bd61ad4310446d8bd611ae3578620800337c40008e1c878701140b58066812b020404a4001876a0f1c15f87a3000235dc6c582a3037a00dc6d68dcd038e01e454c423984e618a2000cd8b0f46009c0008e1700921a7c2f084430bf6212a000c7a3004e08e42f3800100924784187c43d1c19000611c8001076a0c3c15183c7057e3894359854b076a1cf4351872f18410c3e2f38fa90f5a1f3c426830f0bda182415186210d0a19143a182ee861f17b4304846a8473000430482a30f460ed41e382bf0aba152c41982391bb600fc2f7823304de11b418783c308d73ebc49143c3876a152c41681bd155a2fc42a5855918260f0c08180f9181e287c26585230e8230421e1cbf1077a0f0c6d586e906e61b0c1b18bfc861f152c2ae846d076a06f42ac873d09a20c3c5f88aad1826303c36d81031b650c3e4918e031c4a36b4359830f17ea18ec5fb4239854600041da83c7057e15742a582390d462e54359846b20c6114c5c84239854600041da83c7057e15742a585ef08da22a470182390e7a2e445cb89230c761acc5ca48a985460ed41de836d0842105c5c64833800220cc0e181bf05a60332419c06501ad000600082c30f4620cc71088a91b1523668d887cc91531a3415182eb0f9a46c41138d770072) (ReplayFast.packedGroup 6 0x4eb615f82bb275700f43c053a9807a00ec19653a7998e4e963798d62a74748dc5ce53a196be294c0998ca8a73f0fb46f8539d87a20aa29cdc00902494e668e593929beb08cc6fa539787da1b942c0873c948f291c9cb5141a72600e41964feb88124502539ca730a36144c68a4a7394e6143c52f4a47948e3faa9cbca4719511dee8d8877aa72b17bc2f6833296ff04dc0998b7ea0a3426c82882a51d814e4e196937d04754e462f98664a71f093c16c52358e5648d26f0c7531bc14e362e5866482ab05540a78024a7174e2403082d49b571ca46d5538985b60b54308825c9b1f363c6b64d538a26354a9c3c4a109a14e16254855ea7070de437990e8a7031e749bfc789032148a69be922906594df619685f50661365e17b8d969b670a0c6d9537b81ea4baa8f4c59509f647a23d0c7a107594d9e2998d4aa66f00dc092532d80ba056a994c59d03f94c8e2039176a623380c67f53078ade03ec28984ba82b316740ac81fca5e70ff46634db38ce236ca26ec6f3093a13e409c84dca58b1e5c8e8515fa2be0d92960c40117054a3601d8124a5171bcc93dc49d11ef165447b5277a516065a91cc56f2471490e9758329176d49062b783d3247303ec0e7522f80ae016c16a521f82964c4218fc3c1063e0aea50aca15177d486630784f0a42f03ec431520b8b9e175433c520987d21b8c32f8736a40f196c35c51d7a3ae1e728acc3df22b147a624e88f6a3c30bdc1b051d78f1206528e8c8670e613fc60fc805d22913bd67f88ef5059a402a8e3c05902b5467e1e082b8a2bf184c02f825aa2b7182c37c514da5de218a825c7e10f19411602c81609fd70de45294faf90421e1a716c2db05aa1844712c05b04b9343e02d8d0e9c4313ec8af4e1d82660d1a70bc15703ed384611682bc9c1b405c7f382a51d69380e3a68d6a9beb045c1964df18cb21cea6f4c54509d537960d181f89bc31e6c0f44ddf844236da432c865102d0b060a282c09bbb04fc97b40cb83820be48ad40c9819603226edc235022e0cca668ccd11bb31f043c94dd78dce0cc26e8c10b023a0092523c38106ee291a50ac3811429372631782ba8cf7170433d4dc1826e0642501ca770272280a064c0c9004936e60838024969b291c6618135169936de17c80249b6714cc20093369b5b0fec1fb8b4c9b570bec1e54da98b8a170437e4da7879645d414585dc9b47006c0b04d9fa29a08a26cec05b04b1366e11a82bc9263160c4984d9987f607ba6cbc40b0795363e3a18cfe94170fac5054d8b8272361e2ca81ec9b0b0a344194caf85ee32ba6c1c3eb227d35de14382ba9a3719d433b85dc986323ec98347ab80661eaa2f0c5fd0bc1304e2b1932c982317ec7f5433780a20cda04ec00b01390c6603a831892eb03144ba4beb88fe4bca223c20d26cd0f0e2ca937c85eb00ac1e1421987ae4b12035c44700d50136026922e8377086417a40838376020a5cec3db128d205e1ef8816956b01549204a9b80b2481a54cc3dd2651284e1f7928c9417160c960405380a6487a328c407237d076e1f281da8c0b17cc302432186421942504c3e72095264e2038c0a928f15cc9bd49418ae649c49bd493f8b36148c2da4931a27e0774042811e925715b407d83df039d249e125920a922f11942348555011e134407a81ca920715e424885b091f702949a248f9814e4dc247bd1c703d923561dd83af0575212e2ca813503d920ce20492769063051c2058360902f15d40e8480f8b0e0772363c6610e75181601e82b5047d075601d81d50c0a4862328c0eb0d8d1916023921688db0164074819902c111ae28d85190a0e346a120c5f1247104f602e80cc805300a409e8d7683cf078c58a41c3872e09d209ec8f7027a38741e381bd077a06fc0e181e700b601cc03882d5101e205c6e682411256282c54d81ff1629079e00080d51c2210e470641c383ce04f40df846b000203540898d991ba211cc0e1446b878e154c1de8559037e016c02c807300e20b542758b9d142636e46db82c51b2d09061de805b078e015c16a8ddf08da0902231c0a90cc504f60148d77027a06fc0f3846308d619440898dd1038611cc46a8d98838707040e18993132a0092235c13d08c6015c0df846b1b4610ec322446b827a118c1de805b078e015c16a81bf08d6194621d8e0c88d701cc2354463827a0354000865108c637c2328c0571b3d19160898d9888c7016402d8dcd0bf6362c6f084631b81179630384638102078c420413d827a385a187c055106104f6187813d08c601cc3144463805235da187c02900020c3c01a8d76861f387409e85eb10961882120c0551bee06fc02b80591b3a240c6dc8477059a1ee459d8b9f100a01d421b8135145d04f609e860b0c1a387435786b500520c3c6bb85530a96156402c807109e216dc295413d9c3a1abc014813d04820c3e6f88927078e0ef416b800103820ed40e18d77125600d4212830f04e620cc49e893f00490c3e0e081c311f223ec01242419aee00041e383bd019e09ac16d825a827b38742f580291aee01cc31340299c3a245c49880290d6a0c3a014ce1d122e00a430690488053387448b88171bc237c471082c712620c3c70e82411c4237c40148de1078e0ef416b813d0bca249c02e84628bcb06f40df8d9f08ee2cec55a81ff1b99118e6f08dcd1c4217946e04029805a)) (q (ReplayFast.packedGroup 6 0x52662e086f6a92f09c471982631bce1cac16182c71c6252563078682a9271c4c71454918e3e3812a47c5e31c4d52361f38738a917171425654898542474aa43c43f1da152168e988d991b20bbaa41c6090c2209e2a40c0fb26fe48e2a3fc4950cba1aea6d9c0b71b6551f60fc8112a757166c20381f8845704cc8e48371270100ce01985e90455477619393aa89a7016401b84d285d301541638f0723ba0ba2a3dc05505d551e60238068a3db181c8f6547784e2236aa3ad06321c23dbe1888f6e8cfb4a9c33e516ba2d610725bfc3e516fd34be2aa85470991306660c86411a5d51ce2bf84c8a73700549cd5471839a51be40a85aaa8db0f9c39b546b8ac6163443192730b5513362bb851d099951a68ac923703d9519e10c923710954b5617b838925a951961f38df0a8c7110c85244dd8b2a137204ec1bd0139515e102945683e30ffc0f853cb871e4f2a6eec1091bb924fe2bb893e89570f8c900444787ae111a180c301095551861e380290c720ed415f540f805a418a0f2c1b903c949662bd9258a5d30fbc974494187b62502792cf25114208344384f258406081c4364f13a8c202ba787d0911e1e3c941638f12a1234244a07907ca8c3006c092545f842221ba440c209110151761ed81d0a8b716445925425875e0d92a11d423284926ee0098009015d13f627e85091375039608380e4a8b316442c68b80a8af0fec4255455881e0f2aa29c5190a2a2992274d1a909d15146a1d8e88a89f0fb439e544d8e1242d2a25c3b9075e0cbaa24c0ed024950e610d9438a88f162439e544587c247c2087c4a5021d365e0df8d96a887196c9cb54419ba244faa1fc51517a1180616386009bb70fa411a8ddb063e0cb2a1ec3d303a150ee22190faa873087c15d543788863a2266fc5650ac6337aa1ac6390051039625480e49fb73f6c5b29056a10305348f04ed985420a7c76c44ef8be213bc33546018c0249327e0cfc121d20d0c8405433826e50c63798fd8863f0fa418f542f877607e2a16c58508c92e3e2e28b8ea857024415649f9843627e29d4d3a9015d50a60518024821f0be408752b38b92175c33552518be64942072c2f901c91e8e2e087a2898313049594da787d2369aa13c8210965509646f82031165508e104820f113d36e601d8db893f3087413a4943815e03823b3c9430ece250c4fc820d1509250e10889428ecf081c3b3542187720ebc19a541f806e36e403f4b1996360ddc58c4b1396262c6a538c51914e150763cc81ec94e313fc2858a70941f283c1bb8a1099e313fc2858cf0a8370be408380f2a83317bc7d8541780ba017c8f04db7a2ea36dc1e54ff985920b147fc509185920b14848540f859a42ea9bec5cd0b821b9a500c5190a1628025cac22d1729203e053880e9103081c4404d318ace15942b18d30962b15140794b13962a0b7c5894dd7a6fa375a6d1c0131b450ab632083dd05594fde91b8d8a83d310040dc81e883e3165409c81f0a7ab17642e386eca63301f406f51e787f62e0a4a3c0910c7e251a766cecd038e3dca6abcbb7263230e264cc58108ba1ce2649c6d927dd2d3628381352702212a1a2ca7b05972e0c0ff8b0a83d345143f087ed03d20b2c1a24a0394062d323f2c3ff0fc901ae32291e700d532362fa86e898db31b46ab8c9898db1b54a074b7f8b060772501cb7f140502ae055811103ad28f69ea93f718d913ee1108021002e05741b54233991a28f427d8c9280f70e54119807b04e94bee1ff92faa82b160441652a987ae15bc954541384b2367403081aca82306dc0dc8a90815b161c08880aca79705049e54aff81f22bfaa07c6d319195036047918aa7ef10449fb540b879e0c5a056c0ad03b1461e8c39400849f093c9e25409895203cc1e2855e9c3b03fc43147e58f3a1f9470e540787fe331aa02c28307aa1d4aa01c3e52401387617983711c3950061ec8730a7ff173491153fd8fae0c5a9fdc59f0abd4fe633f861486134bac9a4812885531efc3a9830905514fde9ea838114794fd61f883caa7e703c42af53f18d1e401a9f7c3d727c64eda9f6c371068d355e36c8d56a55f0ff49574dc18a0e37029d8c3d7036e1f543ee87ed0ec214d410c53a1a31a08626ecc3d701f24ec410c4a5395ba294c9d080f91f324fb47a04ca9995237646364ca986fa0dcc65453ed909e1baa18ac2f3062946161258409230912ae25586cca7d71b5496253e98ba2175c33c46c787e21b1a57fc0ff15fd45ae8b593b6a7cf08bc03d827ea7cb170c34153e382064eba9f0c3e30dad4f7e17e8364a7bb1a0455a53db8cb21cd29ecc3f7198d4f5e09a8190a78b09dc9e2827ca7ab0df41bf8a52a7a71bec9d2909ea6171b0c37c46d788064c2a2dfc6d10dae16fa9e8c10326571b6418b4dd986ee318a0acc40b02b1251e9958dd9128d4f3e3618cd30df10a9e18382a68eb301543ac8ab4a79b0b5c1c783c1124d4dfe9bf8790a7970bf449353c98716109a9e3c3b3083d4f1601c89728f171e2c3ee515f852a0eb25e9c5f117a520c6658814722be20c29e1c2b9277717cc9dd53c185fa0f2a9dfc2bb007a4ef62f7823ca77700e411e53b98bde0af29a9c10326a54ede1eb856f0206073a9dac0370245362e1ff8d8aa767170437453b18f221f6418952fb827216541a392fb03d94ebe8c68316a58b15d41ef92c5102d) (ReplayFast.packedGroup 6 0x1d662e785c70e57125c31047139d1210f48774705881a4522339c055058e19cc783464588764082319c0fb1e8d186e2e785c70c41184e22084391d0d17f617b83e92609178e1c4908088a7114c811434d933e1d044cd4349869a0d222f0c62f0c660b6a2d9c5c10b96199a1afc0ff01f22a9219bcba9153a03ec506423780b61ec2017c5fb007216f4017843b21de03540698ed12146407c78d8337210a0d7c86784150b66494411b823b21fa17041518e25250a2e321afc05b1e36407c05c923d1f963e4c88184ed03c60d7a2d9c03900b601fc78d901f21460db420a85b31f963e4c0f18b1b07c645e41588d9c8b6746a43899102866f020401c82c524d621043da81e30f9e3f2c11880b921fa433c94d8415246500be2de8039043616cc87789070bc2015c067807f1da2407c08981e1017e0b045e380251f9611c407190ff10be421419b90cf08521ec488092890bc62a8c0179345046d17862d990ef0b7a313478d45bda14609b48678263210a16f421d90ef01a6407c78d84150c323c122dec26d0b66433c851901f082a43bc21385b90b5233522d9c5fb01aa034c76890a3203e3c6c04085b304c6421408981e1108116ce85180d51da2034c78d892f21fe02042fd80391e36407c08981e110824214308805b1c4a01fc0a3825e805f428c01c829321de30443558843108e47543e7802f05de3c6c02b80cf1da2407c20a90cf04da241c03f87b118624a24551455b87ca4ad22a8d4631cf1090e37292d480a3080410589f280070a7c01887cd0f961dcc8d886811f5216f412282430006014419c80931f9a071c8d28f7c8a9317a414f88e51f510c3e1879035087640aa258c5030a1e2dda1e4c61916450f167a184b1204d0d7e26d8b208663179ca44430f887210fc816427d8aee16ca132c57b2919079e2a885490b6d00be0278473250100ae017802b17a1063e39f8be880a72f3c5e486db174d012e01c921c805f00bc01585ef1f6238a402587031c4d012e01583b7077e2b8c2108df31c0a105c5e2402f9c3600bc2218d78805f0efc01780570aa201640fe805b0056370c1df83c905aa378c6d08df31b9e0b140f3402f807200ac1e483b700fe00bc2e385cf047608f402980d5057e063c6d8804b1c35063e03f83bf0b9e014c8bb80d3243a06ac2a883bf229236846e78df31c0a370c0f1841511c1014e1db83c504fa3714029921b1c3500be2ad83c9005600e4017818f003601fc1db83c5043609f442881ab04ca4af4914823684cb00ac01c807f0ab60f24017818f04fa06ac428921d077e023406082651fb647841db83bf083e152489f8d8d1b9e378c6f98daf1c0a370c0e3841506762b2a0c7c0d501a60232017c02b007201fc1e483bf078a155c10d802501c6063c13e80d501a60994a0f80f3033e05049c494131b1a36846f18df31b5e00bc10bc081042e0b143ac427d9c1e10e4709426580560f241db8237047a17cc15f418fa43a2144079405390a206ac198402b80a60c3c01582651af6098438f8d7480a700ac1328e1b0056098470287171c4e014c0b3818f030605dc7098daf1b8613148d64053888617ec400843509aa00ac22180531b86524c394861306be1c02029c4d50e52014c71482478c261bda015c27d0eda00ac57187171bd501a630280e080570c3c015876d00d21c5c6bf406995c609f2015c27d15c61db401586811086110c13e88550bc21ee43b5804720ba17f43958727291e186c34280690e0a364c1238e3480d31db401586811086110c2fe861b0d0a011c13e8855106e17843dc876b20ba20148f684d500d2191437d860f070e387c3028d908c8b1cac393910f1b2a091e15a939080d31cac33c8add1c7100ae3b6844304fa1ca4393880704fa1db442a8b5f008e09f43b6885510921dac42191d51e0e49ac2fe8247067219141618da1191a1e0c6e1805d23da13548da8069005636ba646ce230e5652547144b5fa91e011c78385fd048e0ce432282c30c361a145af87050e5238a48bd8e2296bf19fc71b4ae38e521c9c40348558e521c9c38b8dfd100f0c9c64645e18d3e17823b6c27d04de386a30bc8070eda51e213ec617061e09f230bce050c2e182c3878e288c2f185c7028855061e1ca46f186070e1e38a437b86f909aa139c19c8a912462489c21a46178c2e381442a830f1af62b8c6b88d7307920efc1e2860b0c120d8c6c082d71afa0cf46d24ae39ae21ca43878d8115ba2a4427386f695bb181c02a87290dee2b8c37c4617861e185c13e4855878a0efc1b0830f079209f442a8add0c120b5c5af8e0b1bda38046e38e39067636961638c3696bf1c3c7024add84360f141df8361061e09f42f788550e561ca42ee83c5077e0d846f18e2912e20cf41a18dbe9523384c2208d7890ab1ca48ad47bb8ece21543dd820503fe2b723ddcb5f04162a42187c7bb061e09b41318da49b8b10ec7074db1887e384a6d2c43b1be6383c06986a91bc638146d08dcf1037105478247bb84e2386a301c5f30d7d0c3e6f9826d04c609c41df83c52922381c6f38055061e1bc4301881b067a01bc1b18e2f1b8a1ee40d0880523da13542368db11c0e0edc1df841f1baa10540bf8a40861f09c4131826d2922379c30380551c66525c12287b9100a47b426a830f0c1e526a187cde71c620c3c3dd8da501a638aaa4dc7290ded)))) (q (q (q (ReplayFast.packedGroup 6 0x232a494d0f108863a1a491d23901f649da490c47f17d616ac41ec7f51079241e0478bea91d714b400148e787e2217c32d941527a9239644388b912a6146440ac20d102922be4ab891d173a22ba470c5670aca262c424897691b3196461c48c78ace15944d548bd81fe08aa40ac5ab102a111a3ccc7990b5510b6216857f09a122ee2009466916b120c4c848ab81f20642449c59102660de48e4879d228a1e2441c81910b5603ec312847f1361223e2b48565117521c65db85c70bb24bac2139247009121b62b786d922c1217e1f8865b0e6d21561f892c89093125424cc5850931211e9db8843a5de12da3b6c76d21a120de240931e878b0f147a348078b021f4632d934c8f07196c6bb477f87e6077a3bdc38519591dce2c3935e8edb110c7414759885a1b942c084d08e430bcc1b986f325f519be39381bd0b124592331c8070cde12ac4368663118d19ce16488e1041621c2337c8070cde224c10584ab130519be107820d0956220a331c211116918964d380fb111107ae05881ea8c270f941f088ae8bff083407d94708b7b1d0c4ee449988564de2164c2c9110607fc45a42c9840a0804436425d8af61c9c215842d04b908f611e89dc84bb06fc164423d8e7e2762049c0931352190449940938c7618f4494406f8b3213aa024c003134500be1dd9194800700640088049005e01bc049843f093216f411e807f01a60354328825d2042429478e8ed3084e09b41339067210e0a7c162800305cd097604987590b7908f624c8093047a0974213423d893200bc21f80930092171c008902101a6035403e8427214a3c74769819f034a0e4c7e68f7d047a001c83345bd805e14542de8773138916f601785bd0a2a146c44945bd893200bc21f80930092173c2e3899301a6035403e862720423c74769851511d6143c0f189bd1f9a076c0cc88c7038e3df227ec40724411266037802f093201bc01784fd0aee143c4bd44fd80de16d42cc878312fd126628a8982812700bc049802f0872012426382730e424332174c2730c4d09760248273093101be017806f05d209741138499809200643d88011017200bc2e785c70c4a486c7d88497099e13b427e42e9805e0124113827304bb10fc852841b2041089e11390930836403a113c41708324002037c02f0092024c113806f00220064024802f0b9e171c05c87b124363ec427684cf0b7213f2113c09304e601be037841708724282049c43f087243c2037c439219900be0248093005e184c13990a3219e105c4c78093009200bc309804f84e6109a026c29f258900be0498049005e09cc867804d01260124017827304e2013c03780550c0e089c83886a3082e0974359884120e5089e026841700de181c02a802f009e173c2e386210d0a1acc1138841225d089e01785c70b9e1884359868500de013415082e921fd01be0248093005e09ac842404d81260124017827304d6425c83e8055009a1ea4340923100de0ce485f82270e3642f2113c5cf261501360498049005e09c482a804f2172089c06a8ec6805f43ec0498049005e17ec24c8f1b0b7a013484282670cc5013634290a3058a498402645bd8092024c02790fd0b7a419415090a2805f013c02490fb21fa0354851802f0d3e1db415e89328933034c02442c98b36157a05dc40d181502062ff8672809f012406a804f092a02ec04085d50b9e186c33c91288177020404980490cde034c87d826b05b23c6c337847721222512040c04f214601242ea85cf092a020433c90fe81031a4c0698f1b08ee26d2027c04901a6126434286b50d62428c3bf9487005e43fc78d9065009e020423b82c923b61dec05d477f9dbe44a481a8f230836013c0408477059202ec176877f0fa1198e38f90ce8933407c24c85d50b8e198c33392df20ca024c024807d004600441368271045a048c01790e51dbe3e1c0e3817f10d912662ea85c70cce198c1f8822305720eec31c8049005217542e386630cce4b7c069809300fa1c9c215842d0b76407c24c91bf0af6157c2cc8837085e229445e4837911e25fc10288e6900f3c944914775880a45c212ec427130d024e2e785c70c4e024c024802f21f5024e85185cf0b8e189c0088019009201fc0b385cf0c26035406990fb290e419480f8f1b0062020414f91db0f521eb4340877524d6024c842928904ba096c0cc8339058600147e5476d8eda521c15190fc8edb41bc15091268c2743bc21d90fa898f173c2e3862680931db440385c70b9e189c41b876d100e2e5c3098a910032004442a86850d66211c263884904de3c0c42184170092421430090fe90830b1c92644c78eda201c42082691086131c3098855108e105c01686b50d0a20dc87e85e70542236411448418eda00b4309880710aa211c35986b5106e012484290fd108243fa263c3050c261db44038855108e1ad441b8417061a0c2c2e385d922023dec87e86ed098e1ba4150934d105a0fc449048558eda186c4034849906e4192423c8372145210e41b90ce9083179c15088ab1e0d20de220876c900f1104a1d476d8eda3a2428a89d0900b0b1c02a924c900310fc74547b98e2627423c1c42f12f11c4e3a089dc8c27184c3894773885e26ca27ec4fd138a13dc4de476d8eda110421f8e8b0b8e173c310876d092e184a3b6c5cf0b8e1c4c3b6872b28751db6a1b8e970e26) (ReplayFast.packedGroup 6 0x9744794499818e32c2216c003131d0b26411880a803300649b9857d0a4610ac9ea8810847b103494e40238b3a1c1200cc9a30046274402485cf0b8e0064310823d1b9e19146e685af0b5a459211ec02313a20124001823d04ba0b2433785ad0bb108f600c823c8047000c49b40198006131c00c84970092004400f80230b3214a42158849259e19cc4a14023892e10b200cc49709320064008807f0d7a09cc135842d0b32008c2ec842a885b10b42db45d98092000c2bd825d0b6e0b242cc92eb262a2eda216c57b0855008e02485cf004600642ec85290aee16dc37b842b0b3620340ae842d06ce25e480d46138006131a2fdc80d0a4d131e49b89d0885b10b4001838106fe253a216c00311060df443e442b8006267a158c3df03a5024e05880928007000c15842cd9e2e41fc16690ca81273fe477a40038126000c3098ae911cd0d3605282b882cb100c986409388562744389800308562744438865b28ca4d3444788e70b024a1447584ab0cc622e444384c711c6224c4b54003885a024c23d842b13a210441588495118e25fc2fd8165069a000c27985ab10761e3c38041658c3617ec21589d101260ac44bf8411092a231c216816508f6190c2d5883b0f1e189443b8925102a247440688ea8c8710ac4e88093056225fc2088495118e10b40b2847b09e6131c001880d11c918961ed8b9d039e222407a862501f21d64457461b885a23422fdc42b13a210b40b28f25080e465430942b188560ac44e845d587b648e2263c4f300062382216c8710c250596950842b13a20594158c74b13b105962e385cf0c4e05944c98093092a12642ea85cf0b8e006400885d9003e4d5c21386b90df219ac43892bb015e033406b81ab033e13b20b2c42b13a210b438985cf0bb21bdc1f392bb0562109c9008979035605940018112885b024c24a80190022007c30983e710e24aec90080af0c85024e216809313b110b621589568127024c21589d128ca1c4a049c42b13a222d404990f3084e10ac4e885d50b8e19ac21688711346000c279888f072e0e444b3442d898e17542e385fb085a199a2fdd0f30127186c87886390932024c34f86868127024c30d84990c721adc44b892921e210ac4e884111352260c41a906304c617ec87a88052105024e30d84990c72024c35b88971252000c008801900fe06ac1f390f10856274461c92030c8a1a6c49740938c3610b4049461b8c72126435d861a912f24944c8863f133920d6150869f12651ee6152829f21611c0646889af173a24ea309c42b0f7110b624c86bc8857012400c801f085615ec2d7842d25c212ac066842701be06ac450823c885b10ac2bd85c7093201242d785790baa19ac35d823c885720d43098599093210b4215825d0e02173c2e385d90dee23044bc88ed1316109c1cb88970c4225c24c5c42d0856097400c801f2576109c0668397114123b62e785c70c4e23b24b8c9710d4e1a3c8914971a23a1a5489c48ed906a10b4215826504ba012400c80110226232c03f8ae90a464f52465c929087a10ec74548c1913a10aa41ac6130b3210ac12e8835113b100c8ca48358b9e176437b897925760596011801902ca173c8d3801f019a12647d390411dfe20d47fe46138b6e10b62158a090c721c9c02485ad00524592215c23d092e16dc2cc92550092173c2e380230032176421585230dee1b9c9ab816512f2277447989c9138625c43698fe0885708f445085b70b32126411e92550e0217542e3802300320044215801f0162033497092b50d7619ac1e683e108ce048c216808f113a184c46889c30ade074c3c6914511e627240ff83c28c27227446588c101fe184a465c9a71385228624c80190022109c06f8f0b0d791c06450919115ce17542e386671412024c0de85cf0bb246641df840322ca16643808979221d22860de8049093217542e38871119645942d68ae7114219ac35d48cb87ca0efc21244998baa173c24c88cb11da1cb44cf48ed91da262a48ac59b081607e2476c91511da274424c857d009219bc1f98599227e4c5439c491591da2744024852309324dcc9ea8bb7133d126648a920b132e23b44e884910932267a4c5c5bd1315267e2de898e922b267c9508914933f23b44e889972416124424c85790b9e175434192b507c2008c0088123085a16dc2cc8529009110b62e385d90dd210b24cbc9a5132d266e1db8424932f265c2ea85cf133e266a4d3c0fb1139266e4cd89970baa171c008801f015e19ac4d349ab8da63b8a4d3d20b0b9e171c070842705d21afa4d2c8ed13a2125c905499fa5c21a0a4cdc9970baa173c1f392b50d05265e4c78997133623b44e8920b092e40724cdc8ed13a2482c24b841b2141265e4d789a308fa26e24cac419083642524c3c0cd01bd23864cb850d110d231e463888f10e2238245ac8b5134a121c4ca48b588fe22d24c1c487214125fe2c789b892ef0f8490048ed91da24da4b3c9b911a222744b3858f102917fe28685fe926f1d3c4c748ed8baa173c34192bb0e25232e2ad86828e0b031c38248a1885625da44bc8cb11da07fc44b40938126275449b863f135519ce5db84c525d50b261648673114125ee29082b10df525e64b886f31391251e1ed894692ef161c9bb441f87ca107a4abc74b13a1254e2b488148c8b191480e4945a8de4eda497c8ed0406)) (q (ReplayFast.packedGroup 6 0x1b5439888610fb24d4c267890a8cfb003c00b807e8c2707fc07c85750daa234c309896b12110c1e1f08964839300a48ba83e107ca0134213836d0822175c2e885c9001e008403e838b23ea0724456891b10f625440ff820d11ba257c328896b12b2033c069866b12aa1afc23e809112c219f476d41c98b92176c374802922ea0f342eb821b0dfa072418389b313c221e407c866b1eb10c1e2eb85c9043a086c83b907520b23d6c82686a90cca4acc78284951e1a418c067830710e91bf645389351362247c2ba82f30daa461a0e4c5d70b92003c00e81c913660c4437e829f13c221e433588b7815e3ab243cc1ff041a27744b586d511dd1bf638b8f64839317242ed86e9005245d41e681c921550c1e21d81c7116d07262e485db0dd20874007821f003a0a5414f8875019e02bc16a8885060e1bf4435889910fe21e40db81c90e460ff43fb91d0910b3e2c7af8eeb0d523c1237ec5d1002e00842ed80f901fe05a445888bf0afe4e1c0b088c30dfa4cea43ac5d70b923b8c7578ee10cca4acc24a8edd087623844424797a0c2426c14f8ece809b0f941f085c90bb6086c3cb8875114623f448888f50dd21b54026487587ca109c467806507ca0f841e684110b92003c01085db04360db41398397071647d4374887512c6246c43d894b12a2146c491895b009a27cc40b87910f12065409b87410e2e25744af851d206927ce2eb85c9043626a433292b3092a27cc14f90030876401a4f9cee720c50136806804d1fdd21d62e485db0dd2086c43a89f3201a3d3c7f780f9053e4b1444c49f3843a086c4d980f91e7e3cf479d8f49053e1aa47528f05019e3b9243ac9b110cb3d3c38b8f488f2f0f941f084110b92087400780210bb6086c3cb891b11ea229c13a8279038647d43748a0d10e91e5e1f283e1079a172410e800f0042176c10d879704ea09e40e191f50dd2233c4f98411152221945084a91913228344b149f38bae172410d808f135227cc0704a118aea104439889b312ca28362eb85c9043a086c90780f91e7e3cf47a580470cca1abc34286011e991e5e1f283e1079a228c47e89110aea28343cb88670daa5002506c9110aea175c2e4821b03a22e7404789a91212038424a866493e71ad433241c3843a086c0e14905843a086c13c85511209278636a88cc93bb257c36a89ca8c67101c4ee450d8a1a18ca4eec3e722e92136a11884d118927660bf8e3c82c7058c0c0818b031a39020b1c1631d0a05fc722416382c605f47b849d593aa27640b8817d1e6527664ea8e4502d2395a4eac181031605d471e49b98316063474147598eb2407a3a3c7471371274e466863d114d274603e89f893931b3c18b47478e8e275a48ec595026a24724e2ce43087a3de24e1c1bd0e4e0fcc8ba49bd92c618f44b049b98e9a274a4dac91b0daa24d24d9c87b0daa22624d8c91b10ea03e445349af8b22165c6a54895912a18f444c49a9934e3fb414f9008934f0a941518fe4934b258c36c89be93470ebc1b0499f8da6256a4cec2f327d9265e24092d682871b940a14991849646e24c7c2db11060b524c5d37f22b1260e203919492ff04e41b986f307fe454a4bcc4f92515253e0098009129d25c680d90130e2240524b5c59b118d259e20680c703e9255e287856b0975253e2cd82c1018607da4a1c5ed0fbd24ee921842690c70f942be925310c644fa49bd1491fe2221a499c6d9096d218e9d588e70ca1185e4318617109513d627a849d0b5649cc25b4931a81a2faa12ec28704b924be143919d04bb0b548b9825d057124b62898381290124a62cd91bf000607e2492c57b0b69247610283fb11e74e040f648439086073a476c3ed0e71211e2b78103108d23ae09a91e88c2f208c3ce42b3855e0acc1e5443597d21d1c5e2433f8c0e185c21a433b867e0cec83f433d9f7e0cf47d948e7810a00ec00148e5a292238e1d781dc91c3254407c88b691a315ec2cd83f3227e494c9a491bf03f202140014633841a18ca463c579092616da460c591283a16aa45cc6310112113a001c003229522d60019440915f000c6d348a18006377a44bc0031b6d224e0018c98911f000c6dc4889800637420aac00302a90b0600182c08193000c0644887800624c2441c0031259192e001864a90fb000c68d487780064c9a438c00323412126001928e8c93000c32448358006344208fc003023d204600192bc900b000c8fb445d80061172096c0030259177600185dc804b000c01247b784de50623bcc5cb089d1d662208e648e2719cc97643659a1214a212ccb6506ca0962380c7010e262fc431d8bf48e27190431e8c7e8e0332045fb863f19391ade01b805901d2058490a81288d0f016c13588508cdf18341358e248cc750143fe46459a8e31643388d648c874d6c9698c788c4b03b48b383af227d186e250851d0991073607d81cc8c270f7c04893328bb30f041d9832c8b9f0a7c5c945c78006026ca1445bd8006027c93e44c7898e3e64731816b1e81131e7988e4102d2394a216c35f14220df4506435f86fe0e045d2433786be0cda215c9f3142208044f0425d800617cc4964049801a1eda00fc74f19c90066384911e80230e243bc40038c2610ac0248003085a004400f80190e9a23444ec92cf109202bc49d89af01223ada001c613009200642168003126e274446885bd0402) (ReplayFast.packedGroup 6 0x81455048b988120a1c16a82570e4e0fc445c881103824f0245cc3f10e4e10241439461237624ba3dcc7b91d890ace47d92e8805700ac15941438a3e050a266c3ff099907362b781cc90db040c43648018882200245bc2e11b6522d64e188d09167082c920424387da090a11bc267046d00ce188803288c3118445c42a987aa0aa2458c57f122d22b61f39258914f045c6ed48a387d622d227dc21d09f5227e1bc8dc091330e546fa48958e962f9a446c519202521e643c863291174ad44a4487987e221e2442c72727e90d361f7834c8e5717442e4872a88c7175c2e4821f04360ae423194388e8f22143a3873f131122163a3898490d7086c4d8839d1c191dfe0498ef51dfa0b1c77941c98ba2172410e821b00fa0722192c3250efe21aa439c90111460804469486b913e08144354325864a22ca319c87313ae219c4e78885131a18cc4784885911615ec43385d10b92003c00b85db27d222142cc929f0b6a1484310898d04ca1bb4998807f120a1a5c3549106911715ec1da9435105922162ed85d10dee4fa443381e10e4e005c00e898d136e271c1f392bb22ea03344a484030ce202dc4b786f31e5921fe31c8c3890f70dbc179940a90f3196ca1c478387e21e0a439c74b13ad21be194839c8d631ac416c4633837e1c9c31948678e9a275a430c3d30ae6073a3fbc38106ee21fa3eac6b304f11f4e8a28d868eff082c100886e8e770e1c4c846fd8b3607e233ec74313b519964d48eb9134e3ac41508eb28c2716448e4455d85be1072266c13912f10d062c293da867b0b7c4a0433b8266088214ec5071239088628994808393188413c41c39ea63aa41528f66832716243bf4047899a072402384050806101c1fa83af0ba2005c01085db0df224e44a4819303862ba40ad41c3843a0cec1c88912832723c40dc8283043a088410d8913072227e40e1832d00ca157444d89a101ea04cc1bc851b1f6a3eb47e38dbd03260d0414e87890fa50cee309833b067a3eda19dc343067641ea309d09f06763efa2aec017004206640ad44cd8392011c201933111fd07264898047080625bc2ae81b9099a1c8c0e48047080a0fd44b2893912920f64179828306e61fdc3e988670fb2070c54c8317113626b407c9191119d1576023840711e11336023840711e2276c26681c3122513360238405129224e4141896507aa100c4b782f30372072420383f5002e00840ad889b0266133417089d70c2602c42ae8db51bc1184e202894912720b844eb840312de226c0998021002e101c0ad821d0aba3e541628eec8abb226c010820703fe273c46784cf8e260c22266c40312de226c1b881330042005c203815b05e606e41fa8dbb0fda1f547cb831703fe03d497588ce838701f40e143078dda2eda0e4c1c9008e1b3c1d787390b02259436c89c085d31a0c35d41c993b6013636a8964808f266c007821f002e088400e804707ce270c1e58029000218e439d80ae808f17242ed8047060e109c49c855d07c20f9426786e90cca10442e885c90436013426680cf01aa0ba431c821d0d7e22540e489bd01f2274c46441c9910a3daa026c66513660134397821b12c6233430980f90aee07240ff88ef0ca2166c06985b6899f0c1c213855d07ca0f843328939008e17242ed81ab072e1ba433e84cf009919f62e485db0dd218e42e8821b099a035431386bf122218f4487455d860e011c31c800f043e005c110801d0796152c0de855d000202bc06a84648ccb003c01081a50245184e10d8963119a272c07c820d0391133626682a505464162266cebf05423b22183c047084a109c1f283e11226172400780210bb6070c1c591f50dd2104410d8307099a26c4309900d05423fba309c21b0cca184c73a4665854239fc309c17d113513367ad8f6b1c92179c35182a1005a5212183c0170042086c4da89b30e5e258c46686d901f226fc0e4867d03fe272c477929f02c24eaa0e4cf3f05423cea026c9a50daa267a023c02922ea072402381c31225011e026842707ca0f842eb85c9001e00842ed8123060e1ba402388ad10d62784451838b099a25ac3358f8f02fa3a7a266c8b110d6005c010815b113e04cc72e817d1e71011e1f0830700420f940078123009a109c1b683cd0822087400b821b0c2609e41c58047099a1bf43328899136621fc2ba873105e6217443087e10fb24d4c445929f02c222349d5897f10dd19962eb85c9043a087c00b801d10e6199495986b50d5e15e416b9255130d21ce07c85c90bb61ba4007801d1f1e3d9c43c829f116d13362e485db0dd2008400781230bae005c00e8963123621ec0ff88dd275625ac0b0866b015e255426680911356256a023c021001e048c2eb85c90436007402381ff10e6237448d896b0cd602bc4aa80911d79011e10e821b04f217242ed86e90bae22644d9904d20ee39d482c80470cca1abc39f860120f121ce2e485db0dd2086c07c8f5b1eb221e4959461387c223f448888f50c2621ca183c307009921d606382d4860f109c1b683e507c20f3443a838b060e257c44889dd118a272c4b680f90aea0bcc8c3487587ca2434451820d10e519f64d9820d13c107262e885c9084e0ba40e44307860e08343a088cc860f1d0444c41c9805245d41f083e5079a109c0e4830706da17242ed86e90cfa06940d593571146244447f857505e6))) (q (q (ReplayFast.packedGroup 6 0x232064c40d019126262a3808c8d9b129c36643a7803612a49484075872a08b403a83a6930f197c37649858cb645ca4c0c51914dd25f6285851914e925b62b1896c92f30bf4442496f845a1e0a4b6c5651a6525a63a08b8891c31d0452b432186420c0c46985c511c1259623093fa92c7005400481288523006c075829092c31d2c6b2495f92e61814469495d94e2354c53b495b976e48b461c483d8aca14242d5883d08b10a9e3df83cf07f20a0c15394049253144c49449598cbe193c049495590b60b5a4a8c2f306e6324a13ec52304f9253e36a86d3191502ae1f780aa929b1ca48dd494b81e600924a4c0f901f6322a49ec53319d124e62ba8218926f330c37d93a5205124d63a08d66926715f4929913f007624be205884d010a46fa3e8c5890fa11d7e2cb8671016e14cc3af89968fcb1f948e4492981fe24ca48fc5790922495238ac715205124762c081c90e69244e4739148921f080429948bf81f20dfc8b141df87de02940ef45878b7a462a056c773014e161c0568105117d011e0238c4502220414473490d8b3a12842c181bd03ee45244728325077e49a2023c1491816311402383b9075e030c89f8b150b7923f62ce88e703ee23f4472490591ce07da090c4a10b061b9409084d09203167427e840723164bac39581f891fb025c19248f18952054408589ec91d305040a585bc9193239c46448bf83ba0ebc47381f511ca051445f82c091cf030c05f8024891f237c205858303ea45240a7854f0b7a123c46748df81862f32467c11f249d22fe2a7848e9117030c445464987ca101c32448b981fe224a451c5790b3223f244dc59910f119361f3864d0259224e36c84b8911f124c90a488b817e047c3b9488984021332443c4610c49220622a82c90965211e36c884690fb166c43cc57b0b6d20a6414881e8a83150422b44bb87c247aa25cc4b90a6212ea43bcd8f0e9e363c3a08d04819303240fe48738432412c4ce487186ee0de41b98a3490d715ec39e4867a8964782247c5bd091e02323dcced90f71114e2298eb690c704142de484d8b3621260aa81f8906b051c65881ad017e030c1834625837a18942af40b9918602e2413c28d0119204696f936b0b6630e23fbc0c705b11d1e3a387f713d2040c52e47f781f203fc5724747957e28dc07d8c748e6710d45f3426384c622fa007c00f117110ae007842a8e57003c473467d801e253a325c00f1251192600789368c67003c43145bd801e16f22e3c00f0b8d000e00780028bbb003c45145db801e224a2e8c00f111d13ee007888882ab003c0aa42c1801e0b02064c00f0191133e007888688bb003c3254417801e21f2192c00f10ed0c1e00788708477003c424421f801e192210ec00f1069047e007811e8437003c40841c9801e1172096c00f0259024e00785dc804b003c012402b805608ea026d23f0e71011e0eb81d9075e150c0fc402183564bb200ec59b104d003e0078047001e18cc010801d122e243a010c00f003a01340e48021060e2402010c01d012615f424b85b70b3216e4010821b099e240210dca0b0a5107260078633003a1d1a049c88112090136007801d009a18cc3a3404d809a003c4898093003a1c4c4874093860e0874010821b0612024c92182748127008418383092316007410e821b248609dc0678c390d5e0b640e48949043a024c77a84171ded072610e877f1279013600780479202007610f821b069a011a007c913064a003c02383e3287218e4474808f10f2109c1c889db119e0134962400f864a0724487800f1319005e80486ad205d003e007801d0cfa21e400b80af0c66124c42640178cfa15ec39385d1001e005c01085db003a0004433891712124bb424b854d0b32037437b80cd0a52203409184d109f645d420487f7073a403a27dc00f0042048c43c83af0e6613ec3fb839d10d50726489890f039221cc10e821b00fa09e439580e090e719f443c800f003a02bc2498867109b231c2ebc6590a9e50b20e4c90f1226072448044638de640a2192c89b064a21e4023898c839321e402389d1071e25a41ca894d05e6086c10e807d04f20db42bd872b01be4d74058897d25fa237c48b81c8864b226c489821d0436247423188df109a21cc19288f104ea09e41ca896906da1cac4a680df05e602c497e897d0a422432231c4271226011c1f1846311160b0c10d821f0576247410e8017003a175c13c86b5130d175e02383e308c6222c16188e90bae174413980d50d061af248ec9010956011a486d2ed0e8d226e33e889b119d23c6489821d0436247244dc201122623c4105890d122e072444d491d90e64c84192491b8aee14a248bc59b121315ec98948e9843e086c92b804691230fb43764881921223a44828881040a2242488c3eb101d243e4c6890d8e9e273a485c09119a22e72484c88128bd241646f8881130121ae4358f4090e721cc03e832488a7114c80e49018cfa263247fc2f30ea523f624885b691f747942af45c9881a2212183c5c90bb61f0c992830691eb1af431786be86b708d4450435986b60d641e548ef82ce14a2471c2fd26a123862e9866691bb022422f91c291a70fcca2348d18bda17ac39a48cd871a1bea464c1f703ea150c47148c5864e1e02461c00d0012058245fc039208510ae0e0881128c1014621588bf1502014458d48bf83fe) (ReplayFast.packedGroup 6 0x85624588b881b71d2c64f40b3839a31bc4c180b3140e30c40f28b3301b62a5c61c918b0c722dd4047858f1241036e4c18b9d01221e4c3c887f50fb2208c06d8b47101a2df407d82150bfe14e429b845b182618e46304215930611fc5ba40db87ce036c5be85810e721b3c45f80b483cb260c50383e70fa2201c32d8a9716fa07945ba858f08fe2834047823483cb2a5c5be8b4701b7254405acb530dae2c92059c1cd18de260c05980b501b6288c5ce89f11872462c31c8a6f17e2023c3cf8bea81b716444c1880712fa29bc5f8847f0f3102d63c6914517e102ce2c881cd18de02cc06d880d250a25f405a9145107216ac23f893b15f5036e200859101b602d43cd87f303ca04cc3a48aed118a4bac213897d01ea0db447941e595a230e48c58639120e32f206dc3e708061b5c8cc8aa8816710042c881cd18de3344059880d250a25f406d91c902660de43cd88f30f1e03ec5ce8c1a81b716445ff8cc1198617fa059c5910166036c5fc8c9d18c904c691b91c881b7164410c878d228a02d629991c9197902ce1f386d7175a0f9c201842106da10042c8872709aa03e410c83d70f1a1e448a287890fb207bc0f680b1016602d4098851912a6065c23d806501b60ba431c8087005225341e5823b05e217dc6498dd9062e085401686d10eb616fc24f872508960a140f242e9a69a51b42c082e899a310042c881cd18de201c42f865b12fa0ba46688133118211fc6a18ccf86f2333a668d2850cb646541dd87951769333e07d88f2998711fc65e42e999a6417c36782e91922330c3cd8821260d330e2998c8885d316444a9847b05d131be3038a99039a31bc6618cd1199d33d623f946e99ab01e413c4cd192d23234203859d28060ff40fc8425084e31d409783cd07c20db45ce8c7f0f2221cc17980f90f121f6418b87070321333e6378ccf03992d463a08b50999f25a42558c80998734244b44cad8b22323463a8c9da7464722637ca99039a31bc64e4acf8e822b3a64ec401191a04cc3a085191182326623f8d50991b1d046664c6f88064a148cc8a9918ea31bc63f4c8b92a611fc5fb4c818e82309263fc741194131d63a08b1098df08643c6914518d714cc5fb4749890e1d22462cc390ca61f440c98bb70c8e07241f291990806109c8c591fb073e16f430e825500e609e211ac2bd1c2208d446246498b3a24043248d3098c31b3ca364c4d8b1e2dd2620c9630b7930c628c8a06982314645184bf78e823542163d00320620b1c7fa4a218c7618fc5104b318c7618fc5984bf586fe22aa5f8ca6f146214cc5034997932e19c451848b9970e14cc6a745118a2222e24d8c4a1136119360e0940889eb161432640b9833e02e2015c5f30055061e2c684f482c7058c0c348bf87ae22fa4afc03d12bd2f3e1f49308930b144c45c44bb880612ea426c40b10991d163a291c48e770fc44c246b788121cea2b1c3910cd913d62b184f48333066435b4bcd8a0251aa19bc167066d22ee0ff88ba975f02840704b5fa7fe1bb20e6c74f039927061f6821d0e7107360e682dd19ba120c66742dd890e0b720e6c74f18861d3c5af81cd19ca15942c889c1175e16aa5e3cb9d180d07360e68b62975f20e48a2853319dd2e5e144828b089d0cf61fc89f114d60cf451145ff8aca17fa0e6c74f039926d610c89b4839b2e4c59081cd003d17fe04885fe902b1d2c61f41cd93862b8452c8b5f0a321594677858f0b56205441d878f173a31c460394430cb633dc0e6808f1c222f125bdc0fb18d52d7e3a78b5e9313086c8b4490d84360372478c5830b3a243404f88e49193167447888c9013e025c473832503ed23262ce88f116f6232419288e713112d7e5af8b938b4221da5bdc3eb023a075a5afca59040e08345b18ae1164316743938c390b12462c9a484610c4b189447e4a778e96338a4c4d149077626244724193847e00fc01e81928f5729dc3414045808a05ac3d54b1fa34e07244b14b158e961d046b74ae387c6196c5719206918b0f8c32d885f057e0af41dd88c508412b963a08be895c709bc15d4add8e9629f24f0c9e109d92b2e3a58b86957f201415c4a9da39230da303c7411a7910de303843695331d0453f4a91a2f6183c91145bb87c616ea53bc28b1b9116ee2dd82b8929b100c4a64a5784de109a520c5670aca34f251bc3e30b760aea519c82d0e6e1604669430d861a3dba508c6d916f528362b485fe93f317ac9dc49f38a8648924f6c3c101e62012315c5c50c5527a6349903093c3129c37c49dd845a276e2ec916893af0a2404649d38b02256439e86370391238e0a988e293a34efc15f417782ee38fa0c3d2111c7e398c0c38e68939f170458f49cb838246ba4e3d1ff09d9251635e88f50d051d463a08c408a1315a428489448e93145c46047458e8a1d443a48d6e8e8b340c3a28d0493871d2c68149c18a3229624dfc50b19ed050e2c08142937b146453549b79a6603ec53549b5992248e451f49b399ee31c49db8ae093630fc42a284a70e72261c41649ad8292167427545c9850e17224d5d021088639924d4c1c12709269e1ce88712025269615f82bd007e20124d0d05f11a518d631a899f8116113a438c9a110e2267a4d0c87113411e56116879493430e041be8a32933f29041bf8c60933b33d463786d318d5266e1bc8bae93231b4c25b498d900a)) (q (ReplayFast.packedGroup 6 0x2cc4f148118e9216ac460881107fe2b424f1c9690e82359c4f18b111aa204d428082070b4221dc2b2847f148223024f1c9690e82359c09a85010b4221dca2c85651932081c460895308020ffc4f18ccc94830fd48cc4a2f85c62aba1c2c3e102be012417b83850dae4e624a4c949158a03fc57e4a278db2387250cc3d1079e2fe24b7c0f512de116a506c47f1a8d280654b8219168d04a685993df025127fe280820727ad27de06381d8902320ec3c7821910222d1a4f1cca11fd6317a4e5c20d040e2a3a4e1c72723164d24148809702aa259a4dec1f708da035a358c6b118710766205914903ea150c0ec49a1818e4e2c4b341d991be123c0a785bd107e035c01b81d88bbb11fc6744291a316025c97583f30b1206f420588df0b7a047c2ee82910c8e2682098c6f316a502ce09880b3003d095e975918b012e095a4dbc74f14ed02ce05981310e824aec69e496f85420c4a48ec6751239238631f8d008e0b0de41ea82f301fe4caa147c635051e113a2c7c58f19dd04c6098859d0e0a02ca098c8e10262281a470c96f041204c405988e125762962470c7250ab6238212bc257176d26063a5874f14a925be098896f0e9e29624b7c0b312de16442b28405233227c49708a23173a1e3c41d94530b5525be23f8a6e85030a0429f496d8cee4e3a498c74f178922f63a78c06911b2cbc3208b84883f10248f541eb825e07aa098c131083e25343a782070b22159428c878385ba16aa098c131083e1d3c2d08877187218e441d87f3126233ba147c28f05ad19e606080c50049095e08f86e10dba031412b841705b104c620f81310beb1d3c4e141318b42107c3b380b30cf225b443b894d0b2217d43a78cab026222f22fac5a10f061cec32d885f10aa17d42c0888d10e20cac36f84170d7603542968162911b1684296888c92db19e420f8767016616841d0839d10ee25344b7880d0b2225f44904679883e19e44a6c74f16c522f65e38ae08cf302cc33c88bd0b22107c3b38519124315944b6880d124225345ce8c071166306a4b6c565124222e44a6c78f107616ac23f874f19dd24863a78ae0917b1c9c204828707e21cec00780a10132031401289cb11c519e65c9841f816610148cc88bc8243462c202841f02420e7c4af8405083e241c98b8073018a0b6416a9483051e19e2483c3e516fe47ec2de48bd816622f495d8968920309a435e48bd8e8202cc45e92bb162122f63a080b3117a2c5495d80b2842b081c2b2823507fe085245ed2bb040e164428c88bd190232b49428c8b194122f610385910aca22f464c85aa917b20ec3c78219107245148e48287117a333440887830e76196c42f879523ba511245ed2bb1fd6328245cc219173a2fe2408c839107645143c791c9043231923e8c7d113fa080c4f547d1841a081c54446d1840e08340e6c741152902ce36880b3039a29ac106820715ee500c5b8479f93520092368c79f0da22b72167c2e1050610042248671059d1e7e0e6879f0da21f444808b148fa302cc10386d115951e7e05986d115ba1d6e10682848da302cc0e6875b0da2204461c8bb70fa24bac8c586390d9e03d404788b914324664213840306da490c5138a2507aa0bcc18b87db0fea1e7a45cc8112316023c97580f5176e1b3c61c86390fa224041038b272332109c201836d24862cdc59a83d505e60c5c3ed87f517d62cea408c81113c6080c4c189f690230834103898315051e7e5f58a2e8eb7073436889830f3e073436880b30b42465421384030e4a30e45db92eb2316490c3238097118a334c58f89630d0603342d3875a900f0f9c42f865b100e0afc15d91dd0bea0c9c5af8ae28f3f02cc10381cd0da216848ca842708061d2461c8bb725d6462c9218647012e23146698b1f1402258c34180cd0eb714b47874749841a081c54b46d19532073405986d1041a101c8cc8c748da32a6436880b28e4b27c41018a068da3081c4b4465388fe27fa324c741167914e65ce848728dd02ce0598c4b0aca02cc29c85a38e96317229cc0b305d207344c18539037a162461c8bb72332194c201918b084e118492188c5279e1bb481491cf0b161c345188b3f186e30bc45e8c568a7328c46088abb167e14e423f8c528a7316442d58953107230bc8a2928515390ba63a08c5e81671b44059896d101a15840e685650b4615a43928add0a7219247a880f516e20ba464147258da202cc4b6880d039a231405985650ad22bda368ca41016517fe31f8b0c8b7f1d2c61145398e962bca25dc74b1a7502ce0598a6b18de07344c18b710b2210044de84bb15ee466420192eb084e32dc07a836d026623ca25dcc6f016626f40e6898316e216442008a6b097626dc29c9285196e04cc1bc88f28a7329ac64182190f1a45142998d2c89770f9c4068c8301f208ac65b86d717a9127e3af8a6e842b164410a848b193e332c07c822a842b1644460895302663192059c0b3039a31bc1f3821524022b2a225c47f0916353a10ac0b315ba31bc39381cd0b22100410a8285037a30e45db881125d6462c07a80870896203425d897d046a4c2c09990290e1e23ca225d2eb01ea036c28c82e98b2208ac11a840323310a163a58b0e842b10042c88add042a2034942897d046a04cc460848b199e357211ac74b199508562c881e115ba036c10c878d228a14cc10a898112a5) (q (ReplayFast.packedGroup 6 0x288c23985b08dc725b4204824b15a620cc33a83c1076604b41b545b192f227c45ce878d228a4a9c50383fb092e15ec537859703de02c437185b1147d1b8e1f68739105a1b8c36f841704761af430682d88b632e743c69145254e281c1fd857b14de165c0f780b10f22208c24b8a17139629e42cc92150b6229d427981031125272e4b6886d1b1629d45248ad3106619d41d985da88e711cc4bcc74314fd1fbe1f58d83021607762de81dc88e74a9c24b89090e264bb45db92eb0b321b3c07a84f30b16281c53a8a6f14f206e41fd856b0892127425b881f228a1fbc0f784731ba5242e1be8940867b0cf43a18a58867b29ec24f833d122e29fa19eca7b093e29ac19e8a7f0af6258c5038a3f146225e41f6882d0c7227c44858a22867b29fc4b18a07067a0df452c433d94620cf44bcca1d13ce2e743c691450a6629324b1c49712a71c4c48485b90b3214a24a6c09127d5198e1fc836f05e6198c210449f893e29ea498c5730c7e02445ce9299106d127e3b288ff14fa24c497084ab093d251e4a3869727e1251e80586a92079127e24f8a6a926329f453592bb07ce24c451889f1128e288a498c633256a127c51689fd14ce22dc50f449f893e281a490c573287923fe3b38a7c91ef40a48b790390e2240fa475c3f10e7a4e5c9d648cf8d3240f245cc31f275922ae1f8865f0bda1cf220fc3a3083e0e82425c287081225e2408c9e7149e040c51a4801900251423e8c67114dd1d9e3a68a588ecb29fc39f8a7c893f127c51844f789ee49ea2fdc5fb1f3d07960af81e48eb71d3c6704749826a133a30bc371099f133c10c46078a621d9225dc4bb158203fc57844bb81f203ec63e42e985d202d425d455d87fe1bcc47b42e9816a181c30b80b50c0e1d2405a801f0aba0ba430347499306007a303c0b50c0d185e108820719ca260c5b845dd8e4e4b7c4fb82908abb157405a801f016a260c30345a7851a00922aec55d016a1f4400f860707ce2bdc5b885a7101a34cc266877b196d169e09a85011906111c07c837f26fd157605980b51a6d14362058cca816b1d3c05a448f80763c4a225d14708430f441fc855c870b0dec45540b5870a02d42fa4385842a500c05a875b016602d424783850aca25842df82850b1a2e743c7883b089616aa1c2c4ab042b02d410a83850bea1084245c207159510860598b1512c22edc3678589091e51642b2842109162e1c7a88135257603d462e84010c2e23cc6ae8a0b06fe036a210c0b3162a258461c8bb70be2199c24794590aca16ac41c91451596212c1e183f5080202c42f085a2870b02d458a92df042b02cc05a8b15091e51641c289610842122c2d48b871a062c3c1f38214884315943a485ab10761e3c1428b9d0b7d0e1605a8acb016602d458a848f070a17d40598b15091616a44b083f1091e2c3c10ac135084208d410a84cd101a3572210c403250a108406d836d088e133e07c937e891f14044b04385a8b225845658565040e04d42d588c1107210041ff9145078602c411a800f0b450d0e652842f19450b763a08c3483cb21c41ce8f98830f23ac3818616823f237c24780bf099e233c08f83b1013e16f40aa92f682cb17742d540b582ca02cc2d081e5016a2edc0c389830a3233f497591bd13861bec43793831955061e059816503ca02d45db85a1030e081c2d392eb129a46f48cc840302be1bec5c0943316a5061e059945902ca02d41a1894d02ca02cc67e851903ca02d41c28c71101a0b7467b8bb70d9e4dec0c343858aca0dfc1c28cf701fe289c7d789fe870b2edc61c86470aca072416e81350b56230441c8401228a310c49883c3016225b21a1c0b303ca0ba65db8589016616848cc92bb1ea2109c20191bd0a32490c0af86fb073e23144b18f9f2052334c38591a7206a3fdc13983430eb232ca05ac0b302ca079405a82e9041a260c57042e9816a02cc0b281e505d2163428089210166260c0f242e9930633f205ac749016605940f282e90a02516449080b302ca079417481e50b4202d440692850a4e0e1437d850d152e2c142668ad08a1b14042b2850d173a1e343c891450f12208c3b38b7d16a603ec44f4767826a362c7ec8cc10e06485a286cb33183613345ff40b583ca5164286847f15f6143423f856511721e443c48c8907ce03e41bf889f13fe02d2286c3e70a0215942d5883b0f1e280445c813510221b5c55442e9939633f41f38c1d16122e045ce878d228a184c66286d717c507962d08877126a1404174858d080e46642d08877080e499c0f242e9926a14042d08877190251644b48207026a14341748a0b0a4e4a1450642e9990224d4a2c850d18fe0f544b48935026a081c0dc85a110ee46642ad83f508060ba4425815f191a0a0c3cd8db511fd14364b482070b4221dc28683e10ef632b2286c50103cb31d46458c7e82cb05940f2865b1872143410684ab15c1143605981650a1a079442a858110be1b3c32d8c3909562b8467b80fb05ba2f32286c4ab19f907962d084ab10ed05964f188550b02196c61c80b30b4229c4293895302ca1d9c4a681351f3e01248e58ae10a1a33da0b2c8550b0202cc2d0852714e2196c61c874903ca196c61c8749016604d40b28a0d82be3e7a4a9ccfd0cb630e44e588550b0229c4a2c856525762c245c08c590802283446089530266325c9428cc493c7) (ReplayFast.packedGroup 6 0x1f061bf8c628ec31d8458547bda622109c1c58be48ec324c46a542338a4e08cc802475d98b622dc6a546639c06198c61e475582660de411046f18a0e257235bc7d7117d198e45b8cea8b634dec47941cb87ee0f4420e87fd036e03e417981ca862716c45a142a990da4b7451a429b98b6198c66341cb8fae1e3c0e781cb06260c5c29a82a505360aa2358c0b70ce207c43e3920c853b0e0414e45e3986622dc65c45b1985222dc642436f841606dc1e880f906dd13de1ce827f03270fcc2c4932f0325115e18c82891311112e033813b0202074462d8c9b0402352c487879b0f1e218449080f5011e26445f2431589ba1d740f8413b860a074403383f12622196c2258ca910aa16040808315198e356409d8b83143a1f740478809057e21b41dd8c0b1ac50c5642f86cf10aa160432d8201062a31544a88c32862b08041e78457197e34fc487879b0f1e1f5c49092c30629115e1008951276e16c465c444ba622019c0e8810110aa150c8a78b8310aa160442f82010d9e356408193b71a461e4428783c1904612e21d6d25d04b60daa080d2df161503de1dc83c105f6263a033cc1f03a24c4403380f702020eb40e88761193608045ce8091101a1e4c3fa83ef9ab2020e0418d4a8203307c5f28101060a32a41d6807d012215cc1e781e107f608044a08b9d0f1a1e4c3c891450fea1f6409d8cc71ab2224c1798d630a3e352c4d7844903de07b4058812f263206bc23d896e875b2e0c05d82a79a96358c2178d228277276c6634101860a2c2c080839b044d04062c483f3227e462c43180c512ea093435840f783a24c4403380f70932479c5c182010202326c1218d5917ca0e2417b840904961adc4938d230bc61bc409784f71ac5040660f8091060a0df45f2807d071e092c9b782750c3e08fc01e8eca81ef2c2c2c483f3227e462c3e1844a80cf316c0e8875500ce326c5f287c316160fe460f82df198e0ddc4a08201170602440db83ed05060f441ca8def1d82352c4068d5901ee0bc49d480bf188a4f4a07bc3ad0ff2020e22b8d2280cf307c3aa81d10f82331c17981d107f20c1414182df07de08045c189cd012215cc0e281b7079e28746ac85810fb60a9c3f683ad0f7a1f8c3c6863903a620b408080f7075e2f94605807d1ac64e9437d8d4b0ffe3a04224812f027607d403380b101051f6e6638be500fa36243ed89bb0292311428f80bf060e06ba3edd3a50df637fa3e0c3cf1616331c2c4932507e644fc8c58d5901ea023c43d82ab85060b7c3ed87c110fe0aaa3aac1d10eaa20d460f8c9b05ee0e244858b8311be051c658840b106202fc03e89890359242e4cb8d4a906b20d460f42a785be0f4c0db878f054e074a41ac3f905be242c1008b831a12358c0488a271ab22f9403e838f10691d560e8875503a21d8658587c319351d5658583050b120fcc89f918b0897257c431831917c90fbe65489408567112c29940ab850e02ac1594107850e288203ac39500e902ae1f780ab014a075c3aa81050cf101d603a8107179d0dbe2b9809128ba1e443ec876106de0bcc189915f128128d61eb93d0945b0f5c95486d927c5289e95492ef10d928864b38499081a031c09f81451342086c3aa4a1f80e2009250ec9db231a4aa203ac28700e9276e081887a932f08049d1890e8eab01f406b40678eaa019a4c4c107022e009213dc3671e1209ea43dc6d910f5256e2c49157264a256a03ac075131114ee29d81ec932308b41ca89da91272e0c6638c1f27ee2e72409c107004911e624e84f9108d1156970866883a318cc53d81d108aa204c24b85990b6e15f4484929f112612ac23c8a6a9127044c535859912124a7c213849711264b8453a8a7f14de1b4c23e90f70ac64df490d89449127125c2cc85b70afa242494f8478902729ec22a84970c66204c92a85770d0a14a496d481383a2044c53c842f14dd1f4643692ef255511e623c8892893f28fc23cd331142d11563198a7b08aa29f44c189910956260c95386691442288c518867f0fa20b848644455893e2b9c4f88a6b14fa281c53785730892120423c8a7f08aa204c9708597146202dc4cb44558c7615cc3f9845488f329bc2cb848108924aec5048a310c721f4405b8479240a4bfa24fca7d14d6266495d8a071446127c5184a0d93061d924ccc73f14fd264639f8a6891ff12744c8463394b223fc53d81d10c66245c4bc494d892e0072319c63312c625e2319c633140d22be2c9936c8f2b15ac41b4633840227c222bc56b089211f422b449f859e29ba19ec8550a86217c0df865b0e4e482418f86df0f2a38441dd9149115e034430e86be82534bac9a48409061242cc09480eb13320daa167c4810b2e0b3a0e8c49f14f60cf431992e114d62b9c1f192cf092e12ac9868427077627c45f88a7f0ae61e6c1ef878f03a2023c9664633867a29ec24f8a6b0c664ad41f092bb0ab629fc51189f1147e19044a6463394d628042138497142e0e445068633147e281c52489f112a249542bb8a748c6718cc5034a0d83c2109c1c88a0d13e2288c9d18bf0941b125c2be8a3f149216dc390859914f1280621389e78716285a4f1c6bb0c124f9431349cb8f46235a449ca2314fe28fc4f8933914e90cf619e8a5888e711f480e433d94f6127c239833c8b6348dc48744738e864b3c53f433d94f6127c19e8a6b14b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2152090c6c700cd040696f806681470404033c12101460fb46f88066810733fc58582011705019e60f80a300ce24ec57481d1250a260c4068b831ab2331c165824f1615019e67f806702ce028c40683d10252020c523815927b235646638b0b0416055c16f8c5b018e1034110812f026e4ca46b14159838a0562041c0a3101a04844e18b0b1a723564048820b173a1e4c3fa808282b3059c0518121161617744648a0b198e1bec6b193a51ab2149c95b8d22825304a467f4147835a01f48a0412983ca028c3198129148e051c3dd83d1101a2e0c6638b0b067635620a3c129148e18cc0ac8dad014620345c18cc71ab204cc28989af0b6104a609481470f76479c5c18c5b03da2f920a3c0a302422edc61c86df0476051c5f24129825218ca0abcd3916160e044a04147870e094c30e827717224baa094cb83070208140ab40a3983e326c09481cb025208fc0a3812103ca2f9424a865900fa4c6460080bf0186028c18382a7058237740d781ad077227cc6f2423f8252051c09081e505e204a40a39325161608fc62d42f18cb2125414dc5810e6a1aec37086dd082d0a664dd830709950a5e1d889a2852b0bf408492f6847f33fc5c1837d0402055e35b8420828f04a40e58c9b19fe04a40ab81471616059c0908cc71ab2019c50e8495011e30045f24147993604a40a3823f0932316a11fc14702ae04a467f8b0b1706356462d820106fa1b6423c93ef1ac62f94178814d071e249a0f2c16700cd051e094816702420b0c0f28147229e102c68488df0a86019c32c8df10e6a0ec4669823f075907960ab81e4847f14942f141e5a5820f5467f8b0b1706356416f820106fa45aa0abc12902ae072e9508be482af04a40b3936b00cf33fc0338d388253307c0e5812102ae51941f389830252079411f85810e721b3c64d81d1068a2c2c14b918d117d08fe0f2946503a2260c11f424f87b61d5211fc34519360dc427141e5a8ca07448cc85891ea2156c5db88c5084e0fd407a86cf06da326c62d8d591a720f5417982830e0a15ac289853e839704a46634157983e326c67f824f065e07941278129024229ec1ce837b198e0a640638b0b039603e40db840d07ee0a54994812f02a2055c14d823f054f196424a83f885370bcc1d58535276221cc38188be852b0bcc37d93a51ac6382444f82950f0d0a661bd8b0b03960b7c62d429587aa1f5c99f8752847f2c2c1b78d3883cb093c3dd8129148e0e745298129049e1eec0f28a47073a372c0908a7b05363ffc153858109420a5414c8659092a405c15182a11d6a3f9c05186ef047e25cc4f984d112ea17142e091a50df213c214ccdad28220f5466382f30fda1e3414bcb0b173a34e214ac29705320a5475a90170c0a3f9a153c12715fe3d0214dc129049e1eeca088a47073a372c14d424f983e093c59082a6849f093c1f9880f0c66056467f424f97ca326c090812907e6064c523839d07de0dac23184e3176e30e437086dd0c8e024c30e824e83cb280c0f244e39ab22e0c66380ff0a2604cc382878b0321118e6f881d087df1624393918b26923f9c7ff84630542167447e8887202d0dae0908129073a0dac5db8c390dc21b7432380930c3a13dc9e28d0f0d7a03548c5436b825229cc29689a682532274094432f94f608ce1058b0a82532f94090823302520dac3dd832f19fd0dae12580c70fee237c4b38833029e0a34012807901ae037c01e87d4865f0fcc4fb880f0c6605661028b82825333fc09482330496048464d8b0b065e031c3fb896d1066056433a83b31ac611e42ed8d58865f0484119824b025228f453d8c9b161603e460f840923ce2e0c5a68d6303da196424a8975065e0fe417e815306d61bd448e86ba865f049c19788e31e96171c1518ea483db04844d78b0b183e34e45ce80910f1a1e4c8a287f503da095e2c083ee8253048411984090e4e06f42c483f313ee095c975918b101e04a4184809705fa03b491a844f0abe167c271841d94e6407a0f6c1ef03da02c409786e287f3171c23443138816237c0fa831301b90cbe0938662852303e40c8832f099d08ce67f812114f6316c60f8a1919360dec3ae8b831a12358c16f83f90e4e0a44585820b01f22504283841d04663cfc69c90050ffa196424a84c50f1e22c23aec2df07f2081420e86b78ff645149b34233824e08cc331caff1e7d04866b58be502424a849884121a6220f9c90081208c0f0dc43e0412182424c4430391910689181e98892bb0c0d14fe3ee853f101214f44944607a622260c5c18c1f18b6352c1678d388bc701f48a84121a622260c0904463926e1bec2318cc6865f181c3c24313829e171a090cc1f17060c4c090832f26864c42197cbe502424a8433143218ade0bdc5b3832f01ea1b3c421431397060c4c95d931086272f9419081210cc60e5c18985e306e63ffc1708c5a864304849a786628243307c5c193110eba04843de8a7b198e04cc1bc832123222c2c1ed8221101a3562190cd390ab61d82090c7bd26221d7453d8cc7193604848c88b0b01f226bc140d1c90fca08ac3cd87070d6d048669c863f005234e464d83d514f6331c09994070e42358c0908b0b173a15cc3e341219a72326c66382f314f60dc420283e70e4e4bac9a4812101ea0c848598d59079636d4289856b0db20a023e3c79110e6185c3ec8707117d) (ReplayFast.packedGroup 6 0x36121bbc6d315b105162c88c4c827f259c0a2813f0932031c206807700fa118a178ca9f06ee2a8204dc09b05d202cc1788a990e9e203420e928514b1107653c841d140d138e23f8a44899b290c4f28b9d143505966d48fb08137026c9cf85a110ee0c1499e816488df11bc53c444d93fa277c5ce89f481370c140b2933d0be9023614680c1089a026c04644a39c4a0b6210fc57f28e634bc10f8464849b01cc1268062843f128c10f448b8ad215944f54487889e4fca0bbc16d02ed112e6a080fb15f10bc6182816505e20ba454c83ed0e9e4aec11f42f188964e7c178446f89aa1bec8fe902888c7169c9c4444b8bea0c140b2840d24cd1086333948b0abd0fde4f084ea86df0a1c1f48918828704340a1816483af13ec0eb42098ca627f20a1c1431532050c1048a07040624ec4f84211827250c2104ca07041229620a1c20704220ba40a1848a8423084410385a106de02d45ab4165812a04340b283f7153220345039285083b29d42668a4887ef05941f0877b012a04340b283f7026a140426a815f083a1bec64684d50b4214aca18441d821a025426a815f02ca0fdc09a85010b4217ea1fbd28512d20ba440684d50b42149c0af850128ca3e7c09b874b169d05963a78a590bea0fdc1744095812a059420e8ae9126a51941748a78883b25840b2c16515d20252165c0df01ba01c42e3416582ca025405982cb040e1074a328a98883b081c56e42cb812a02cc0b2919103ea0b2c0599465153231d42b493550a322fdc1e0c5910a66120c3cc42cb83ea02cc8c88add0596146456e42cb8596203458a42cb87c22c54142858505961ce436783c11a8622dc6ae43c181f617541e0879082cb0254574816487f301dc50f421596ea19c45c34165812a04340598acb028751944b440958e9e050c2b2809507f207d40868b5d0b2208543a08cfb0f86203456d8cf1040624f48a2883902c9085610a8a50828702541fc875a812b1d3c20e83f9016607d42d08095028621da04ac0b3012a080c57085a10f8621da04accdf003e1644677847f0a6633dc8a2850b012910763a7810d16c50fe62fa83f7a73e2e4a1f7c08500490a9e24a82a687b7159c2b48a94879f1a0c30486be875b037496880e083eb07d461743ab80fa2baa19ec487107907d619e8ae903e9091e12391e0868b04e42ae433d868a0cf451287410e9630b4615946505d10d1619e874f184d0cf6086833d1462168c94283ab05d20d14a328649075a15a43a08519186a314409983ff1182120c62343ad8e822ae21d5c411232208546254345840e0834541433d867a0d121b7c9110f750dae55582e5156d0cf619e939f0e9e1d4219ec74f06790d163a78814867b28a405a8c3a83eb1d3c6214157892a171c070411f8b9a4eca086c157021a260c63f410d82ae1d3c63840d9823e222c08681f5208a036219dc6f318c90bf63a08ac682af1d3c17e932302ae33bc67e842f19b5055e0ab8c0b07720ebc44c8bc4865f509c41543258de632f218fc67119dd0bf63a782f107da0bf411fc23f060f0ba452c42fd87da4802178c5a112ee21da165c3ed0d8e37c42df42bf85d22b72153c0a90cba11a213bc6fb205230dc3798c5884bb01e40704257983a1bcc5ff425385be28ba127c08f08d109266a886711add045e0ab811702ae052403b81ae847f37c42fa423b99ea2e72119c6eb007700ec01b80d68443037c06b8495015d087617983fd280a11ba0fec40125cd079603b81a5129506fe44588f082f3102c424415580ce21da09dc3b1049104a681b8e6b030a3d2a080c05d236e04f2065cf471e5e05e471f40c99ce6062c838408380161dda033c0670d8e019c1f88727020204a40df8083050e08f4063840d0b9236ac12e82d50196028410d8611049a01844ac80c91172150ca2740838252019c255821d00ce04a496f81010106059c1f88727142a2034988865b10be215418f85450a8608840aa83a103ca04ec0fe83bb057e026419280f3120907f60df888503fa0a24192413b8276331a0fec0f311ce07f20f2d1df239650bc15d41558442365c14481e502a908860508d9a82ab0a2420585430a8a05544f680c303f9079620591df057a02840aa81e48277059c37d93a50a4e04ec87441e585ee0ca4092905703ca0d8210ec067020204a419e931082530404094933117c907b690482870cb61cec42f88550dbe151c20b86370d721aec10e860d01a20b62094c08302ce019c08092df0f76203409441e98c1e024a0f2c01516c9072e393800f22ba031421541298106059c296841c820304a403392e1020104a60948c9a82b340a47a387111e9104a604181290c0e019c08092df18b62c2c69c8cc725e615cc25582f316160f5c0b3834517060864099878d228a14ec0f4413b82ce1bc2094c0670202100c1f8842482432e5c2af410199fe020c080823319360f3c988810100ce020c0b388550ac216045858d59136a1e4441185111a45041e2c088ea814701f49dd40838242020c03380a319fe4aec017c427005e201a051c1d103964c42041c12100ce020c208931103a2196c69c81070276326c0518099014204a442a4157988a03944734129858215142a181f903ee0ee406188e70ba203ca051c0671c222f92041c0670d8e1044033931125be028c5c18d39010615cc225873b011e50f43c987f504ae)) (q (ReplayFast.packedGroup 6 0x7c60dc83d90e460bcc3d081f08407007c62d41f5803e4e9a0f6c73f1a05076e31e863b180506fe27c855c828b0c0ca2a40db803e352a06cc3af03f102ee0df80d8816b03fc07c8b04816702c46cc409b873e109a04ac60d06cd011e20e8b08805f01640ae401f8136007c04a804701b6011c00f802f25422c5415f8add07ce46442c286d7050a1ce411a83d7088e03e436782f306e24eba023c09b003e025405d92a1008e31fc05a94650165011e00f80bb2542026c0a2946505d2011a0a2c01f01764a8404d8935153202cc8c88c750ad20834223878d228a05143a0851906fe317c267812f03b607ae20387c4828b007c05d92a11532026c49a80b3232231d41068405004605144b48207191a1b5c1c5824b07620ecc1b081eb05a9076e6358968817700bc00f809b012a2eb205ac09b192d025699e8094805f00bc213801e808f02cc53c402f912a007c023802f01665194572402f808e007c182899315ca519495d802f0176516c05a8aa9287e14e20a1cbb7021b334c90d40bb803e2b940238993060a2c941018aa9016b4d5c0ed8bb725d64f3c0cd81a909d9011e04d8be2803f1d3c05a80bb14b2168429d8877003e163c02388d915c2093c28b8cda816b168429d8877003e2364570939f18e2163c6778047016902ee2d0853b10ee026c67e801f19de011c6f883af11b22b849cf8c0b0ec602ec10e824e81772b8463880b599ee050c66d40478b4221dc29d801f1be20ebc46c8ae1013633f42c4820d1816296200fc09b19fa168443b853b003e02d40238c71012a07b440687c3017622f467b8ae10ec6162428581f519dd011e04d80b5003e33f4086804715c2082424c876319de168443b853b0b02215445e81f5043b145466d420995c20c142b28cf7137e26cc423878f0a6e1742023c09b016a33f40238763013602d400f85a110ee30e4992918b0c7233dc66d808f0679043604d80b5003e33f42d088770a7616a41048ae1021a302c24c8d09075e0eec67b8cab05e60dcc516808f0122465c45e4209813602d400f85a110ee2edc61c932523164bac367863919ee336c04780f512ae0b2422c41438906142205ac0b314a202d4670409b8b42026c0a1853b25762c520fac5690475050e3a5809b047e0a141048add0286036c58a85c907ce07d45aa8cca841f0ffc18341f5841a15a40fa42098e96026c2e492a117cd07d62808524839b0ec4a12410d841e080c570409b8b92043495d810d0b9208fc2c6850105d2125463a8569041a026c63f821901f214943c68791191a45143c4831312d20f0c4ff80b106da2b948f883b3106504c61bf8290821b1724086802f0b92043409882e90b1904c61f192cb051615fa086c5c9041204c408682e928ca109c1c58ae4821b172411f820902620ba4a32810d0da2073417e81f509c614042b48741190e0f0463c41cd8da207343908acf05ba15a445d41cd8da214041ed81cd0a4a2d42086c5c9047e082409882e928ca1404086842706da087463a8c8d0ad204dc267421d841a31d2104cae9028504c62e4858d07ce04c49ab86d7142d04c62e4858d1306519411f813109161c9427f844d08fe13343908208826317244c184d525421bec10e9029067604c43908bb48263135437d81312051087611f821d168e080c564421d847e2c941018abb15620874568458d953217249508ae489c71d045a2444d85d2163422685aa88ff28ec23f8a38899b138c521444d907220ec8a2878f099a11322e8c83b0f0514e65ea8b990a722f422e4c74f0b3d093e24a824f19b516fe408858716f5093e2c08855117a14e400f824f090633ba127c5810cb215a442a88bd0b5620ec3c7824f28b914e62b485388b631bcc655459f99b610bc67745898406083a2c3c0f901fe2b62292c1370c2d08fe11f85872322149415f45878b924dac292823f0b7d149611f85c906134b7c2d8430785c21ac211fc5c918722edc2c48727037a13542d088d9047e260c49d918f1ea20c1c462830901da2592183c6470a4908fe3a785c9047e2364183423f847e07842e48c390c8e23645db84d50b4214962cf8586847f1d3c2e4852507e608fa292c74f16c6172497581052692239c992918b10c601c461c84d50b42037c2928cdb0d6a20022e4c5a110ee4644174842715320e5c57245bf936e02d44c045b1a6d6256a2c3d3250f8617c42c481bd0dda473c22780130036161a2d3c6610ee10c4e063831281b3203c1d78773014e0362266cd8b099915b600d856c8b4705240d745918b0213222bfc4950cba0f3ca3f456d872a26245e745678eda154420a89aa8ac338b406b40cb93aa032a2aec56d11fd0e161058384849b031412643ab872a0eaa29fc56f242d14f64be8a728a7717d4988436f81420dba245c2e9091507060e0884a840f081c309409b82ce026a0a1c305028502561828094816b114405a42e982ce0ba229ac3f113a50e9e0e083a6809b1ca4026451f81a638b210ac215167d14464dd80cc89f7190447044f790c64baa095c1b301d204aa10ec1b90272087214ac14105290d1e09581c124d908761fe82f30b1a0dcc27f86f3043a0d1c29e87e68933147c25089ac88c70e3c9b2441d8de62b421b5c2f306e60aa2129c25306d5083e5b1820f152d0b2e04682cb018a171c987802480f70e5417b824b2796487c03d80250182) (ReplayFast.packedGroup 6 0x32e4ea80cb02de05ac0c28f9e82df39a40b78e4a8bbb312c3388d2c8b1f1d342c7431f863e310a1e3c8e710ad04861e381208a1b06ac2dc44b196ba10bc5ac44798a8e47ca1e4c2a913390c262bc88c70a9e119a16fc3c9163212c487242cd8a4209f2155c07100ee0354069898d07f109f656f858d160d08d61bf8b4c826f20a4710407b86122c3c6ae813700f629f4111c0fb053901ee09b820108f2327c27c849d11120b342ee807b07da15ec2b783d30402168c4168ccb1a9e18e41c48321121e088c195879b0f1e1efca1e808f17ce264461182df05064e7203dc137040211e464f88891996317403d8be6826f357469284f9093a2e1c16681370612104426a827d0e8608d44b585a30af60fb469d8d4f0d9e20b431c8422826f0b345c38d5d14fa0aac303812f026e143437e458d8c661632184c1c50c660c222c6c2cd0b1a327c3248b0e8b1b1354208830506120aa44f743098b1a4dac18481d08c934dcc48881d08c670aac58785dd25d603d414e8b868bbb10440f6458f8e862e121bacc9f01fe2c02155c2cd0b1a0aac20588b5161d0aae2c682ab19962c3c1ba81670a0e357437984d50df61044505839d0ce643a22c6c7431add0b3600f858e85570aac00f87430b190aae20882ab08162c3c45a81ec85574a9c26a8ccb0e862c3c62e8d6f0df615f4573918b1846023c1e882df05561c1464f87ef0186215c0308c5d0de619fc16645b18af64bc22d1c57b11d915a600f873f0a1114962ee904889333a3c2219106822f1a1408b801f0932264c3a244998292045c00f873f0a4a10bc2b441178e9a045a1fec4411d1d0f563388cbc849339e422090a2822f063c3428117257e063c30992a70d0a0c7c33f86fb222608ee2d88cfc822f148408b41b3890a122466e4149a68e063c11d41179a124a9c33e8c450292045c4d680bf138e12a401283f90b4606cc01f839b19aa126427641118cfa166c2be88630222239c472423b8e9a336a0c7c407031e450c4c1823b0e7e328211dc633130608ec32483d50c260a0c17092a70d0a19fc32880b11306500c1fe82f30e7e2c4412481b71bf21dba324c4ab1306178a323d0cb0d4a448a31bce9d02fa3e22319d3c9031f260c0c7409ba4ce026a30bc73f1a79010606880d30082295c93146138c26260c953873f18bd184e3a692a71885181e10583d31259181639f8d04837f03d40df45fb8b3224222facc230bc71cfc61245dd8b824e320c1c4c703062764725418383063cc479745d5955a18f457a45d196622cb431e8b6e8b9322345b645ab955e17fc57945a9a0163c540f18fbc86e30dc417986db230d0f2e7b3900902fa39ea1b0ce9502e23f4a17dc361045a0bec2fe80990632204a1adc3e90796225c1ad80a1065d13769be921a865f0ec48cf41e5833e079212dc07100fa096a033c4f307da1ce4367882d0c72019c1978ced19e6338c67c849d0846335a25cc56b1101108e224856b08fa2202197c4f307da260c47781d107264d3c21184051aba0cbc6b28b8719960c5405b8c5c865f2dcc6948d45197615ac24e832f09b9019e27983ed0e721b3c41686390b3214840e885b708f612bc6768cf319c615ac97f880b10464c1c25c8adf01ea0cf200fc01f00cd074600f81d08b43007c636458f803e1d5a2c6c01f1ad1162600f8c628b0b007c6634581803e34522bfc01f1ab115a600f8d608427007c1094567803e29ea2b2c01f14bd157600f8bbe8a77007c5854539803e2f92246c01f0919149600f8d488a33007c6904517803e2e0a28ac01f1ad5142e00f8d388a13007c6b64501803e307a27fc01f1a45138e00f8c76852b4dc408a82950a46025c47483f9035d1336894929304291266315918289173aac8e9444d8e8e1132241cf4508763d22226c44d1e8a3d243558f3e88ff12242428aee88e7007c0e8820b03fe22945ab848116c1115e56f8205152511367528f3f1e76173c7a443db87860f6c3a18ae087b7082c1ed41ed83da08d2223d17f0dd110763a18b1087b707fc5b143c39a0a08141058a9486df002c004836f01990f064029168875317ac93c436b87a649c44594361845a0fa48b4845716cd0bee1f4839527ce229c44c861d05f61172151c79705420a8c75d433d8afa360a0aac01f02a90cee2b3811286273124686875f1a250c1e03e80d527850aa600f82a9060e019c3a18d60860f0aa41838303122e0c4a183c2a9060e2c245c082010e9a351c6b284971212347c2eb84731a6d0c1e15483038e86359a154c01f02aa09f6154833b0e9a4afc49f83070606245c3a1827c860f2c3c3a1891716210aa63a6874306760cf4183837d092e0d845c4890925da148c2eb82a886c3080423c92ed0a4634642178d42867b2bec2178aec84fb166c95f849704fa33341b58d5e867731ec2178c8886271d346b242a9836e2df45ba8b7110da15bc1548449103e0ea445743079a4a10bc6a743039aca332c6ae836b161d0bf65bc820116010ba61748b410da62d12174c6d5142101ae737903f207201ac7fd42dd8e2a25c2164c63f16ad0afe15f8bdb0daa2ea215fc6d30db22eaa148cfdd1e52078c81e428b8c322f02142c6e90cae4eb2127c743194108fe38b912c84771cfc66641ed8e8607b211acd050e9a35ba10ec6cb0cee1bda106c24b2799082600f8c9a840f306431e863b181d))) (q (q (ReplayFast.packedGroup 6 0x44c3a38f4284db038416d80c1015e4a9c42781d11196044c7cd8b49253e19b43a388648387101421384250766047c04d82db18ce005c1d892e123324a9c136827300f2099c067867903864a7c0af92f68387101421283b305ae16e40e883b1084e499c8ca82c3082219b4294935124920c041a2926503861a1420b85df06aa0f3407c873a879b2c1407f8ac886af2ac407c81ff16510d561ab82ed06aa1f348d8848a86af3d8c21d8f6486ab0bb414f87cb27ba3a9a0e1d2650cd20d541ab85f503860a7c1508eac86af0dd433485f506a21ee40ff847e86ab120c33285e306e90d16089844c85b70b5413380de84571a5c7ee41cf8aa2073c25788ca839f1aa40cbc6a32209005e202919924ce049c94f857701ea10941d983cd0762109c1b692e1232a4a9c08f809b0df60b6c8fc81cf068a16e42db84f306aa005c20b861f0d7e19540e8822b2052065c0238ca100ca262c4658b4884571bec08986e30e4a011a00bcc9f22fa46244f9822b03a23284392801686ab0b5c1338269119631ea1a2c11f080a026c16d919924ce049c94f92a7084a0edc1da83b3084e4b848ca8493092e12bc0e8866904560d54060834508de0b5a1a2c1270aee470c1a24355824e15dc1aa83458ea215341a242db823e101404d8425254e46649338127253e0ecc97091951722131496d85b90d0a124c8c08bd303a208ac1ab82db22fa111a1abc0d304f20d5c7778946839f047c202809b2332499c093929f0aee10941db83b50766109c9709195254e073c46387510b6e0744257845504560d540608635051e11be134894706af07fc1a8435585aa0b6c13388dd01ad073e08f84050136466493381270aee10941d984270a9a073c16a826701be0d162d684c8839f1534202919924ce049c2bb81cf099108ae34286fb008e2ac488785ff0ba9073e202919924ce049c94f842507660304058858b0762047c37d91f9013603d41e6842706da4b848ca92a709e616b40e7822b068a011c81481130dc609cc29280e113e622a21a2c4052332499c093929f023e4a9c8ca8351133207fc1a243518e7e2e221a2c6fb20520d143819032868b1a5435686a10d4e402c804916d200d08ae093929f01ea0d541a2835108de35941158135131633221aaca93160e4d646654351868a07fc53e4345970a1d0450241cf8df60db41a88eef082e187c35f85f30caa09e40e88065032e044c371804703fe2e04379842f1695065e37d9029032e011c3c3878f039e4564298857316de34d41a28cb486a3240416b411f880a3fac3668721232a1ca49ab919925c24f24213842506aa0d5c1d983b5076e0b5c388860f06a215342a18599023e1d3c42d8685092e4b6c2a487b10c4e232c5e8454989a214a21a8c2d505ae4a9c16188c703a218d43a883511de2033c06985b70aee19b405a85491f021d7617481ff0daa1d6e36c8b028a933a9479f8f4f1e8a3cec356854886a30b5c16a88c70c6a1d440e880cb254e0d4424b85b70aee02d44e281131e850d4616b82d5118e18d43a892a712aa1df48be929f09be0d442af85af11961d5e3a3811310c91d4e0b88e468ea3049c26192a28e9f1714a4c474b824e058a08fc11f24b91d1636a86d91ab51ca639484051fd646645644729880a1c84213838d071607148ca92a71fd6328451f8745024e3244369872886a74f24366840506a64f1c4b391a910e91b363908427071610148ca86cd17d11c0680384550d4640ea366cfeb084e0e2c1c686cd0e021d1450b4455880a4654249849708a91d262bd801e8e8b4a7c953836d0e821a1496d84f3175a2c942ba81ff0e922f8a3a0c73f25b6327c6b28b8709e603e409a81ff13151c86213838b0a710d4e1a983b325691c0636684270e421c042bf8feb0e5a168433681c5071a049c07d8f4f081207fc21283b30a2e0d4e20480c710b20d4c43a47018e423fac39684270cda1b340e2838d024e0e2c95387010e5203e47a781ff16491ca6396866d0e521cee07d8c908e533d3c392c1ff168d1c0695387210d9a3fac39682e903fe1c0c81440178e5a19a464f8701002d1c86213838d03a2159c24985790e2b4c742dc46cd8ab6109c1c58aa88093012403f42a385464142180c6cd06020572388c40925e91c1631787a30d051bc639381ec8b7f144c68c45878b7e161c55e46efa12a400c0bf8f62840f081c68b4375993e03e41ba46e99efa10fc7bd432d87220cb20c6c18d02fe0604867418d9ef6063421f8f728dc7442c21d90f88dc316bc2724671a4ea16d21b5c20b06d5013639c882d009a261a1b8c0ff06e117f61c385fc8ca708545ec80b7174517762ee8d3a88af194c22b86db0ce22a0c1028ab28ca7194c0ff820b114a19c459c448196b6082c546416f82de1204544465b840a07fc32d8adb15662b5c09a87c88903082c5ab447388e6115c36d84811512081456a46db9516081456b431f863e340a365c6cb0da30854102831f0cb51b2e365818d02e63f5a365d0e702ea3f1235cc5451ea91ade02886608d6b3f0c0b48f7289b30e044cd44d789ae13647ef46b19f4639ac0b58f4a8cfb3e940b58f4c8cef04d467e46759fd217a481346638c5226aa330c6fb205219765f186f31769196e3298ade8caf115c329c20b03fe2d82303c607047505be102816e8c0f082c023418587420cb20b7c1ff15a9) (ReplayFast.packedGroup 6 0x2bb41eb87910fb24b8c14a8cb305e60dcc4a8844707ce22fc18b8a5d01ea1474250919a87cf13fc1e68aed12a20f9a223ccb325c60f3457681d1117e0f9e36786d504ca4a7c68b429589fe166414a830525c60f3420b8193024e231c0e8837f1e8249bc7a4870b0e2e40a47a786f520be19b41f3857b0259105e94f84fe852b13fc1f98294880b13fc971804114b614cc515429589fe0c1497183cd024e064c14a872d0cda1b547a74295852a100c8ca8d26852b101465982f3079a2bb41eb83050f221f6427f92e306e6254420b8193052a345a20bc405196613fc3c887d90f121e343f092e3079a2bb42bb841703a203e445f889f0d9e099430d8d1c882f5194248891f242a2da44bf8d1c880b32cc3c887d925c60f3457686d5117e29921f9d29f028d0f362029191070a0fcc089940309fe0f344a68cd6880b0e1466d43f3870a336c1e684ff095e15f48cc931b08060c521e6c3850292044c9a08cdb16d64aec18943858e9a0e149b081470bf634921c2c01f070908fe1e687190e0608fa1e6c3cd22761c3489543cd8e161c7489942db85b60fcc0c983cc87e7138c2c080ff0ac90f3616d8747176e4d8a1c2c7430a310b6e16d83218e061c5c7c642db9f161c2c7c8429da53e227418a427b8a464bb2121cc4700823362111cc73276e341a0c9c0f525621d1a0a3c24319b64d8468f814714ca064c576824319b6071413d822316d613fc14e886112d6343214ec29d18f609ec27f822316d6141c3c88789070a227c097891519650a7613d84ff0af60f4c1f6880d0e723464367856f229a48e213dc0f901f609ea111c743053a088c69380f904f734644068c7a8487064c5768d1f028e299428381c509fe090c63d80f907ae0dfc13d8b6b026a2d345fa898b074a1e1c69387d7052b2724132427b828e29941218c7b06fe064c57680f91a3e141c0e284ff13064eac16d8d26848707149428314838b051c53284ff0226064c576820b19b605242579255123616e20a3c1470486044c0e2424389fe500c4c1840715da349c121930d123e303449f91771a1a346499c8c7a8487260c9a08d24838b4d5c18a414784f6349c66d84ff1a3e064c57681c5062a4afc5b583fb07a60aa417b838907da090c68c84f9093a0c849b483ed09fe15ec4848497259e175c39c8c0d1a1a2e445ce81470f1a04bc3e9427b8e86336a0e2ccdb09fe044c2cd814904f634920c9c4ff038a347c0c981132806166c66d81490b1a09ee484936083270c540c98cdb07ca1b5c5e84193a6c2347c27f83f312662dac0c983cd14c9064e27f83f31266044c5e8857d15ce455c14a838f00fa462c975819318f63464474886306fa1b64128827b20310f369bd829c8307032c0e84177898e060c0b9817686b70d6c7bc43c58a9e16d21adc43b1ef90d565ae81ff15b50d160c6817a862b1bec8148d1f0de632ca180d0a3087e4292106c40904190bd6950853885b704bc4c542d78e8a327a16acde925b10a3e215835a84db10144d042298b3a030c70b4207a74222fa0eac01f0a11073e1bf8c9e83871d2c0e8415ba06210f473641199c9610f47ce40c980e20792035d10f0c8e1a3434590b680a709fc98182748083047c202919925c2109c21283b10766005c1cb804100a601ac08481190cf24e244dd856080d74b842029195084e10941d880170082014c0d492ed0cd20e5c3149267250606948cc92a7023e07540e781130cca2ac45f78c0912a22fea029c427080a10941d8801700820ecc1cb926725c24654953811f0586056c9c581a3033e4bb43148669039e044c0e1866d10ca081c2da8545019213a4029806a819302c40644207872e18a42cc88cd11ed070e2bb88032549056e2138405084a0ec400b804107660e5c9709195023e056c24b851f0c5219a40d781cf002e148c2138397080a047c9339199254e044c5e48ba7154625445d8415b884e101400b85b90a4606ac06f80b10a420e5c8cc92a7023e10149338427019227145ee815b162e040c540415b86da2ed45d6935917c504a646580c997922c745d883151795010624988c7059616e42a681a3035203ca00bc405084a0ec4953811f002e026c63380410af2124c463931b08f215340af846701e6171a020c11f080a026c21283b3084e070c020826701a60b52020c405084a047c04d8c6703864b848ca84970cd212bc00b83b7076a499c2139199254e01040af884f02b64a7c00d866d015e035c06481cf0ead032694f866903a209bc134828f0dc204a43ac82490d463b54064829f06ae3dfa094c66903a2044c3a38129078a081a020d2e1080a46540e184970cd2074408f809b002e10941d983b1084e032c2d785ad045209a402082d705aa19e431a92f70c9a14a2114c017254e08a40e78112845312bc358869b0e01010608f84050136005c21283b324ce109c970826900820b520e1c1d1080a109408f809b002e0ecc933842725c246648ca92a70586104416d80c1038603840578027109e00f4136826905ae496c17a8577253e16dc2a684d123021a14114811316923e6a114c6fb138a0d5435883452052179c02380f904510bd618089c505ea0d560b4817d06ae396472882a11c990bd64e2866d0d6219d41a282f50d421a8c85042f5858602d4114c2290f5a1ebc3e7876b05da3e5c17a8e60868b418c21e8e5e8603)) (q (ReplayFast.packedGroup 6 0x74400f8ae7259e0a4c372804d098a08e43148621084e09ac3048313039e3d747ba947b1ec1056e9a5801e827f074400f8ae7259e1d241f887390b7220342628c9f01360d6c07c8b0e82535184314829900f201cc15c8805172e0e9c260852882330dcc57040f7824e51240909168818b1ab434a909c81870c7c322821528ae1e743c4850707020652060c01f259e08b402940b18d4a1a648764003800601362dc801e8007000c06f40338cbe0fc400780f7030a520c9c740038b4e007c57392cf0e920fc4149872701860b0c02080c1018a10ac08c804d00062ebc01280b103824d7407086fb01360b6c0e288ab0c4218a42fb85cd0b9618342b686ed089e0aa439e82190abe08ec15a80f1027e393c17387cd0f9646c43408033048a413a058c0c3018a030400f8041004a0704058839d10e202e605c809a8163030c06280c1004a013408c85a70e921c9c05883a70a5102c60618287003e4b3c1f885c30b96193c15d822d0c460712001c04d0232030c062842b01820a1c01185a7003e2b9c3a483f10e4e02c4093836f1142009400194490abe113c318886b081a0aea058c04d0232030c06280c10b4e007c57392cf0e921c9c4c480e1014207141a388ab0ef21882026c11901860314215801f07e203040208287004602c457392cf0e9215342cc882d0e72038432f821b056a0704026888505a2056c0798221035205ac13a8128844321bc13a86b682d7262422a415b82be068c13a846c809b0fc41dc82f900990466061801f0082008c2d392cf0e920fc4291851d038a22ac31086290c1246140af8739101a131411040c38b4e007c96787490e4e05ac291851d038a22ac31085cb01860174080859b017e07cc070844f22ce086a061c01f02d6026c2d3852303a2147496780c31306099408c84c5138a05a40be8e5481871d240e288ab003e05ac96786210b96169c5738727018610ac0ad859b017e07e4070844f0772086c26192f682b7026c29181d10a3a056a061c01f02d64b3c04d85a70a46074428e8ae70186056e1b081198cfe056c08c83ab842a04d4322416b8e920fc439c8749088e0fcc23f80cd038a22ac3b4813d003e4b3c2d3919502d61152110c39d082d05ae57381c5013618a457583ab245607441b089c5023208840b58e66890713cc69d848301f63572241cb0508462be21f9c3f308ff0264070446d8c5207121f9c447089a020c00f92cf0e921da40e283f3263a4a8431443f3881e0fcc0e2801f259e11b423f8b950c5111fe00f92cf15ce04942fe862888df357407d827c88db007c3a481c511564b3c22accd30c410d860e8867f08e61b441b0444d80360054066444790fa007a20bc1ad03a221c4263440d8aaa113c079832b20bd101605091b301050fce3a483f10e710f9e3a6867716c50f5e244809a879b0f3435486a721290f3686d86ad21310e1686d869521d50dce07d8cf686a71d345704343847601ec6b2433f8d5627a218bc38117810c568058e7d02fa3da2189cc9f06ea03e490a827c85e7401c467902c85b7271404d429d8aaa12a44eb8024853309c431441139872044a115c2990d5208aa14ccfbd0d1e3eea14ac55101350a36217809a84db07fc07c83ff026626bca34424f9e4e40ea121c50717e908f60b38586844703e407d8bf2844310f473240b5816a093a10cce91087a43da09fd0b7087a3a02063c4d9141d02e6866843d1d05008e953801f12ce008c10c835303ea1bec12180c7044204fc29380b90a7a0e442b185a12265088610c822307664802063c243254e08641a985690a2a12aca01840d018e45242a1854d0046259c14a80df01ae1254111828d0442230c0d1829884474a9c10c83530486008c2b48515018e037c11e826d0d660e5c1114295a54e08641a98023018e10348a485430a9a259c09f846d0a56132a121c4270431088e04d852b100108669538154838b232c04d41939002026a0c8d011087640520acc51b013505261a18ca681370e1404d8cda828f400c348900a822720bc093409b828e071427f81470226101c2ce947d02a213f41e692e3130634240a4929f09ce239c01384d524ce109c04d866d0326049c321807905b639248e0833f1ebd05260a382f30225051e27f81590aee051c0a4925482b3051c18989830529051e121814728ca13fc1328a090be215ec0c892e3079a0a740c9812719a613d43108493263a05620a3c3130322051c1e68aed053a088c2b9821918f50a76121829d09fd08d607c823484870c4c0a383cd15da0c5449c82190ae6342c9db8d1706fe03e45b584ff070a090c200888f169a347218ac19118f50c4e9718a6483234b8c5328b6b0626064414ac147079a2bb414a8d26862713fc2bd92bb250a0c542cc931b118e0c4c2574295925634620c8d285082e0c520a3c191028e260c5b5414789fe064413286cf0f22208c3c6914525c60f345768147101a299468c85bf01f615bc25b853723920a520a3c14718f50a569428cb2832306441f984fe8323064414a8147079a2bb45b58d2718f634641ef92850eaa32ca0c8c2950f221e2427f859b062e16dc2dc857709e613fc9d5812f25c60f3457685291a1232cc1bc819101f6346218bc14909fd0bce2dc8149829212ba14ac4ff25c607445318295123e1cfc5304295a5c627ec3c691450809051e0a384ff079a) (q (ReplayFast.packedGroup 6 0xcc3a485b50b36021c069806701362b9c967800f0cfe010c11c80990431030600f80030926074401987490b6a166c1f88739010e034c033809b15ce00ec0af804901de17f406083bb019609cc1358f0906c5032e18086e9129208f4282841b203d030600180330e920fc439c80d528c2026c15c804d110a09c40c6835d05ba407a024c0590091026628d86190999010e33f8042810f007c3a492ac80871b2c0bd403b80b241148e6815c80671d2400f8003092600cc04380cb0076010c033809b15ce4b3c40087591156460c31486210182014c3068609045e026407481d10dd626e41b38871219d03a608482a9063e19e416c409987fa43fa01dc0870066007c001809b09262b9c967874907e202642cd882d0e72197c065803b100203a409581c281d30cac0298628819706d40b181d081331d2400f85b5010f010c019801f0006124c3a483f10e4e16b441687390c72193c01480a30abe13048e791e5095a03b40d6817703a1010e019801f0006124c573874907e21c9c2cc803f0a421474416873903a218e43278029074e028c370817723460494050803b05720eec37e403f8b62007a019c74907e21ce4033801f0006026c57392cf0e920fc43938033036607040d786dd0dca06442cc859b105a256401f8287010e0abc33f80d7080a113426588010eb2092409186292306106c1c78042807f166c04d849315ce132c01d8099021203a40e888010eb2092432b8609019500ee01f84050075026604c859b0aa62b9c09180250336026c4008629071e09340a240998136026415c905b100107063a483f10cbe20b20d7c01f0006124c01992cf032216642cd81af19a60ca404d88010eb218a41ca85fd03a2057c4ea41af813618844004043863e08ec02184411d41060e0d78182836715340c8c0330317249400f40438cfe0c7c11d91308067019c00f80030136124c967874907e21c9c2d6882d0c72193c32f8029014613048e780430dda491c4ac828703960c9c15c80d1006614841ca86fb0c52198c2a8841b051605d611d910a81471184045c44f0116035a021c74907e2000c00f882d0c7200a432f84930b5a13cc367806701362b9c96782930e4e19fc05183bb05122e5c09080870982473c24d91e501ae491c0fc80cd0ed2113402184ad0a4207440ba818502de195c1a988a503fe108c24041858cfa39b20bac1d108ae400434b82eb09063cf2051c74907e2000c00f882d0c7200a432f864f092616b403392cf0e4e028c29083a702ea02840688461056a086c412855f239e1b8403189b112b20d2412a831d030905d63a483f10006007c41686390052193c2d684930e4e0ae406b83271362267c2af40a38cfe026c05182b917fa26ac2a8849908360c7a051c6390052034423080a303ee157c0adc4c1239e4792051c63900520264230855f0982473c29484ad0dda00541c4840f051d019e00f800309262b9c967874907e212bc0208a0904ca109c8ca867f0cbe0eec1de804d00ce028423082b501460e5c1c9815b0b5a148c963415b8c52064a051d19508060ef41dc89830136074405185b50b32057c3ac824901971a5c065818b02ea396a065cfd702e23a62051c26501361c9c2d6855f0982473ca2486ed065a18a42a886970931019e1f88003003e09942139195077601342018a090c9e4b3c020867f1306124c57382b901ae0c9c22680830f020e5c137826103a2048c99680cb0b5a019c28e89b1279e13c2033c6fb0a5218540e4404d81aa10a415c4003803e000c033804d0a1a109a026c0a30006019c03e801f259e18a43a4935d0b4e026c026861902b606441718ba1085e2e7a0c8c67f063e06cc87a415b8cfe428486184890bb9028e001806700fa007c96786290e924d740ad809b00e201dc026811715ce01040a3801b03821bec371823b008e0aa445080a30342506c083c54d0b6d028e03e8629013601c435c830f03ca080416f406785b6019c11082870e4e0fc416881070c7200a420f801f15ce4b3c406842d013618a405181908443019c16d801f05a20134967867f101a10b41d1809b0c5218641c2406787e2007c2d3800300f20b4490a807305b607440268ae7259e1d2403382210046051c11681c102be043c438882d235618241e64221803e1d2492a801f259e19fc03385a705a2485404d82db009a2b9c11082450e9a06ca122d0310d2e400a110c1d102de11cc32d89950961019e00f85a7000601e4168921501360b6c0e8804d15ce4b3c11c82bb050e0a2433f822100ce213423982448577000c1338073252e007c967823905a210ac16d83f10e4e0aec15c864f019e20342ed839d001e0d2c9fc42db803e0b4490a8003259e01041328427232a19fc23c880d0dba08e41dd84030a6a0e7c37d82670c290b463a48715003d030e1d580c2848b115c87a422d81364614110829904d646cc06782d884431bec03386070dc50656006801500fd051e10d867901b904fe30c809a8147008c028406785e60cfc0a3404d80ce013409f85291136007a033c01f0e9216dc00f92cf027e000c02681ab084e169c03e862901361d249ae8195034201c40d3807707e215344f68f01105a086c15c80a300ce01ee03d8bde8433357432b846f0a263d1a0cac6fb06861b8a09fc74907e204fc39c416b84362afa09fc0030b4e056c09f87491156) (ReplayFast.packedGroup 6 0x2c4c0d790c2842f166435c84ea83cb0e2437d81cf0a72067c0d581e50d72125c11c81d9009a2e020f2c077039e14e40cf81ab034a506c1fc843303ca4bb42dc80d5042e07c41558206842f151c1e24207842a19fc58990ba83e319e441341e5836a070c5bb41d9827e2c8a0ebc1af2145032629c81a50afa44fc1d888690356035404b86b90191073e29c819f035606942cd81f90772215c03b80d311ce1ae407941cb8aba007c909409b890a026a0e4c47d0135070e287809a8383141404d41b58a06026a0d9c443013506c6220809a835f10fc04d419b887a026a0c8c43b0135063e21c809a831b111404d418b871e0bea0bdc3ff03e105de11e881082eb0fac0eb4111820a04420b6c4110551058e050825c817723e405d414999620762043c087003d051635783a882571d244e041299212007a092c713003d0486976801e8237063c2b4410f8b46007a084c6130ad1040e48b801e81ef1d0c69e40ef8e863542075c57d10d200dc41f40c78006199a061c2490135030684a909b0d3a426204cc2e505c62e2a03dc1ff00f5021e257887880f703e41ff813300f614bc140407b86fe081c267870710e5019e41688910e69013626b8fd509b644b2025c74d1789010e24a8493007f15a428a40338b3219c2018c5d10b91003e2e9863111f5000e00f803300ce026c9678031008601f4290852300060a2c30c807a8007007c573800300ce00cc06a80d3006200fc02181ab034e0684967807d0c52003c849900f1f863c6476681e308362a12007c0310006007c9678033008601f431481a1034e148401f80d301aa019c573902108320134007823b0df6012c7ef404d8006007c01892cf0066010c03e862900ce06848108419007e034c33f831f05222c6a025cb1903c63ba475181c705e1010e1f887490006007c01887390b5a00cc06a849315ce1c9c02184c52736021a021c72707e21d2400f92cf0006124c01980d5006216b439c882d0c9e04a40e8946101a6010c25e84c10a3a0484227804d003600ec02580c30181012e1f880030e92007c01887390066124c2d68727008612f4090804d259e074401f806715ce026400f80030086124c40681d101364b3c30c81ce80871c9c1f88749003e4b3c00184930066035401885ad0e7220b4327812903a200fc033809b15ce010c4e086df0a52031c07780eb00960db44ee8619062d03ae0e880eb0187030c7a4816d1f4103be00f800309261d241f88031105a193c2d68727074e4b3c01980d50e7204a401f946123ca471c273812106b24fe2075c3a703a2034c060804d051219fc0718051207a3d2477d894708ee112a025c4930b5a14a41d380d515ce012c026828901c6048402884df0e1640a2071c07900e60092025c9dd0095031e00f80030e920fc4021803301aa1ce401f80d300ce2b9c143800f009a45a4063804b80a2403a021c72707e21d2400f92cf0006124c01980d5006216b439c882d0c9e04a432f80d300860a1c15c82630dfe0b62021c0310096007c001849303a200fc0338ae7259e010a061c17f02e63cd2060c6b5201d012e1f887490006007c39c85ad0066019c2498727009a0e8c1448b970a5201e4039879e808719fc02580c10086424a060c67f018240f40bf8f88818319fc060404b8cfe026402580c1863e115c1bd8947193d012e060817f00963da2060cf4d128e0dd204cd093201e012e3548656807f1d241f88003003e00c4416864f0e7216b4249803301aa5184069806715ce4b3c3938023237e07dc33f83bb0816068415c804d03a221140259169046600fc28e88712126403c02190d50d260c7c1058b0e80873dcc875869706e900fe01d8da3090d00c6001803301a6035400f8043007e00c42cd91bf081626f2018c0330086007c00183f10926019c57380310132074406180730136014406040c387e2000c01980430062026401f8a9b006e035403f80c3021e0f02061c01f0006124c1f88033008600c404c81d1007e2a6c033809b15ce4b3c07182870cfe030c11c80c10cae0f9c11540c381860302074c77f04ed038e00f800300622b9c01983f1008602649da84a501aa124c2c881d1007e2a6c069806701364b3c15c804d04c60a6418080c10186003c37d88710836146c7e08148818719fc36540c18a36407a04cc03701aa01c408d8109134a20141834031808600cc01f8a9b003e000c1f880d301aa019c57392cf0e92062c2a789d7105a1ce404c807d00e20694155898923be038c075830705520eec143831f04b219fc76b90a91e42422c8358031042d02661f88749003e000c39c8043006600fc54d849301aa01940338ae7259e07440938329065646cc33f86cb01864092043c03701ee01fa021c01f0e924bc4043801f000600cc1f8806701362b9c9678749105a1ce42da854d008601f404c819f01820abc2ec82a90c521ba4065cbbb1542040c5d240c1808600cc001801f0e9216d42a782ab07e21ce42a680990282067c03e80d500ce026c96782b905320c0495c86190cc21bec868841502e902660388077036227b40264043803e000c01987490b6a166c1f8882d01a6019c2498ae7259e07440608099019619bc11c804322da0b62065c0990182007c001849303a200cc3a485b50a9a0fc439c806701360d1402683a100f201cc4f640998182007c001849303a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c30f809b011609a484185f921ea2ad4161867a8117026c850815905760a9430f8273055a16bc468808b0bd619ec0f685ad0b5e0b241de83bf0abe0e5c1c88765095e03b418a8689079503b63a884c301da3102164c1ed072e0e442128765076a0edc1f28751062a0f2c34484ae85770ab42d788d104d2187c15d81ed0eea4ad215dc61f14d90a9630f82ad0b5e234453689f90bde414c2f585ed0c3e429c8558ec321521cbc15286891841022e2e180890926022a0acc15921450ae621286f0855f169400f42ad8c3e00fa13dc39502d9050e0cd8e64822b03cc083c6a50d1642a204dc47b0bd617b430f803f0b4a041c1eb809b0e7e041469541078c3e00fc2f585ed0b4a041c0f6847b084e09cc12a872f01e5041e01f85a508f635340e48d3b020b27cc46340f383363a3202fc57d14263074079805f0236041469b8d4717020b3c0208c5881e703cc67e410581e64dac8c88d050e7e017a079c74d00bf03cc6b2849700be059c50585290b7103ce6b2849700be059c2be801d0b7203cc7a8842707ca109420186fb073e057c2948907098a01cc12a870320523a4c0b88fd081e733f41818d65092e017c0b3895280bf015c6b2864901e6041c04f827b020e025c24b857d142604549ba810501be0ab40a192eb0242218c0d4805f04e9050e24b8143055b32543368d550db2095208ac097020a125c0e2410580fa0fe408292eb17c1041e24b918b18022f82079c4970c921cb40798105022a253c33682ad012e0fe412a40f3892e03cc2918f5681e715f489f83b110d2025c39684970c92253c33682af07f208840d0810701e50abe24b8254855b03840d3822085570d54102820b151d09c60b7863f1562082c0ff82708487462c33441b58afa1fba098c1ff026a165428381b501f20dfc1218131074a1e1c38193fc853b18145b0428f8e9a2d8a145cbbb177a2a845138ba485130e3c11d423f8e9e08fa002c1e3000a1e94109425584aa43da143c19d11d221a2140d0ff03623a3a09cc1390de63f4213ec75b158d09c659582c916c109ae74681b121f909869ca833326fa189a12ecaa1177a2ee45dd8b8d0fa22e9200ac5cd0b8216cc033400f801e0054009844f08410966a078e8684ab066c748424d82ee049c4ce8f7684930a3467642338b562ac431f85d483b734140ed8233180905f6358824902fa05a472c42498ea63cda119c63d09f634ea111c3d307a22ac20f0cb0301f2067e64780fb158d04661118ab081ef03dc672406f833e4a14684857900de07440f0874907b604620a9cb7d03fe081456c4119833e15e42bb82330b5e4a1403781d103c21d24107901d033639940a98f43023203dc0e480ee848b1d0c6af415380de067c2bb81e10e92150c2a2939b10a21a1c99b838704e2054c278894310cd08d645286da8467067c94287490b72053624b81ec80df067c290814d00dd083e80e8191204107862be819f8e924a1443b407580ea05b20bdc573173a4a640cf40b38236057a02bc057140e07444b5856680af015c52c80b31446074436389788167015c116805714b2159c0e8817b14620784537859709264dac4f8820f14fa19649cf8df1147e0ecc14d8a75276e25443c68a49142e45140598832841f015c3b341e180ae29640e8820126d627c20bdc05714b207449b589f1040205ec9cf8a3f06fa0acc537417b80ae29640e8936b13e2080453e88b714dd015e0e88a6f00ae288c1198a0702f629fca32820f14f905ee0bd8a01149105ee2b381e114fa08d45188a6f0466281c05b805714460a0c0e888a314f205ec24f41e194de08cc5038057041e288a02bc233140e074411a83e30ace078424980a901c20eb406e805700360914005816a848b07442b38493015203740708057252e109a11ac0410acd083e2b381d10af2124c0208427263628c453c820f13ce2922119c56703a2247c50641d783ae4292117c2ad0daa0822116c97914b1087e2048287245d08761858f84842f2eec3698bc28423082436a8508839f4c341f183bb13a1022604481ce83cb0794732420d9b52460a01cc03500720cba0f4c20d08c6087449341e5836640820ecc4970c51073e22f844e82b3056413981b11cf105660ac8629039e00840e8849503b23ec430585eb0bda27cc10f89030a7907660e780210c5205640e884950e1a063c85b41cf8362073c90d860b0e1a3a020e7c7192155071e3a68ce4836b07fc11a41a587be0f74558419f8122190422d404d8d8607a2025c52102d900860d5819f0a72073c0d5853900960084466819f27560e34026813f034a2f7a026c0210c52067c0d5804d17c506960da81d9027e08445d9404b80960084314404b809606ac072c0e520410086010853881cb06bc80f406f8a8a01ba064cf7d038e3b4a025c0c90a7206ac0d280e503ca05b40258217092e1ae421983c90cda088687b818f220108660c890f6842f06ac06480e503ca05b40f6804b8242012c5e041f1827e09f4103820103b103961c480c90a72067c0d580e503ca1bec10b849701a608e410c820103e1086637d823b040e3cac0f18fde842f06ac2dc8538840f04fc5e041f1954e2a7c0da821083cb06ac0cf8539039f166416a40e5871201c403b81cf0a72067c0d581e50b3203941fc8217092e0354069823909da13ac1fb8555053a183c0f88207042a) (ReplayFast.packedGroup 6 0x455400f42f992c6007a025c04b003d005e00b801e85eb228c00f40eb81d6007a01dc03b003d0bce218801e85e34c0400f40338066007a175c751003d0106020801e85cf4c6c00f42e38612007a16fc479003d0b36166801e85bb4b6400f42db90f2007a16ac91f003d007600e801e85a34a9400f42cf92d6007a164c8c7003d0b064bd801e85774ac400f42b9a756007a132c265003d0ac6328801e853f4dcc00f426d9412007a133d2cf003d09268df801e845f22b400f4221a57e007a108c4af003d082642b801e840721a400f41fba42a007a0fac1fb003d079e2cc801e83bb16b400f41d98a3a007a0eac523003d072e290801e838315dc00f41bd8b36007a0dcc491003d06d62db801e833316d400f418f8b5e007a0c6c57d003d05ee2bc801e82f3007c03e81d882eb16e400f4163803e01f4010818f035e058c24b862921a1058e03e80212199055e80f8157003e01f424b862901c9055e0c7901c82ab06cc73c414d8b66000c4e740a38c62028a082c105003d04268858e93031a43e207cc24919f1038e94f801e813b0efc04882b8812f079c00f408b95ce007a034d2f9003d01861f08334807f022c80f401f807e055400f93310a71007e04e80970a2e16140aa81d50412007c29d826d05ea159a00fc15505ea02740aa842703aa4644285857104120f642c280e30122159c1cf80f90d7e18e400f80df00e6241c1b8857e803f007c7778069019e2dfc2d0866d00c101a6034827881f3055421381d52322142c8cc80e301221abc139826f11aa140432080f281c702740ea87230122025c00f86bb0d7a18e40aa85170b0a06e40a685670a724cc410483d904da14ec8c891990ab6142c1dd8427040615c4137834d0a020a0c957885d04221cc205fc3cf0d7502ae04881c480eb02ac03a4097803e21dc0848229029a14e42b48515012202740ea87230046500c0f584fd0a76080c0a880bf036e0f7c2ba858511ce038c04b80e103a2023c0ab828302c603e4957878d0561058e29c8407228608220abc5390ad21454048810909fa07ac0a888e702c61402084c01f10ee02740a68539080e450c2b381090df607d42b48515012214ac235911521d2066c0c88e9b04e644b20a6c2f502a9047604888e71219044697293bd0d7d042e1a88b8682130dfc1bc858881b718a41c7802d01b502563138fb10129036e06c80950c410366314802d230502ee2ca8e20813f00b43144091892e007c43b8497012202742c2409181b2027c05d8497092a11ec17a81d101b6142c2b886410892024428b813303fa1e6c3f992fe8123101ca01853b24ce024411740d9813e02ec24b801f092a11ec06c81d115d2080c06d855b0a76142c10884492855036623d8495092e02ec04f80d90406008c28b40d981b2142c22480da81b3080c2ad853b0a1607fc0bd409f892e027c28040bb892e0752056c583037a05d406b83b7011249142de40a781a6128a052c59703fe04cc8eb91c8813f125c29c80ad092e109c053839105ea007c0528b7f013e19b42d0853d2201029e24b849505ea0744213838b072212ac05381d4815b125c0aa40a78a76145c104826d0b09027e17a852c813b1c840aa4097801a01e40ab40618a5a088201bc6092495003e0e5800f0926029c40780bb015a1dcc07083af013a00dc325400f801e05e42cd857d022221a489f809f012e0b0406c400f82f205341f581d1280606f42be9253067a282c085811d036a2324573809711ce0f1c02f82670076037c0e08023092e19fc030859b02123c3c00791930e650536a0181790b3615f40cc918b24a621a447283af017e192c01b814d01c106660bc857d013e24bc0ee80cf01aa07ec42b8199227d07760bc809f125e0a7ca0181d102f20d7c2cd8129073218a40ee429f82f2500c4a681ec84cf15f41df83b70c9644fa079c0f321e5077674181b321a104260848be682f3007ca01887682eb160c8fd81dc8293237c0a487ef017e150c0ba809f02f1072ea0181ca84bf06ac785423784be18a2003c007046e1824359825f805a188211bc0070d6618a2003c007046e0a940d0902300b2035406990a71e3e3b54844910524d61ecc8d891db20d24a5c86986a9103508de00382a50342408c06a861104c608dc88290a71daa41a486991db053e10543d687cf027e0bba11bc26723dd001e15d86112046016c069825f01aa429c78f8ed51f9e078c164826320d20af4003829f1efe27d411b817321a50b26853816700fa008412d8e2521a60b0c19c841500090aee06a80d3214e3c7c76a90231f9e179484442ada20a064487942a5a1fa06bc88241598d1a428204dc72f1a0900b630f802d084e17b42f582af03d9022e0d88e64805b187c01f808b04e617bc2f585ed0c3e00b42d28e711d223a3415086a30e5e30841528e64805b187c2f685eb0bde022c1568055005a408c20d815914da4432016c5eb0bda169404d808b0bde00b48368fe90d461cbc20d84af1a0900b630f85ed0bd617bc04582ad005a0a8419887a90d022ad42fc881d05860b24351872f05750b2633d91108577026c04585ef0bd6187c61089f9146e340420d80d11df10ab61349089211a411c150803f0d461cbc2d28c211fe60a9651b841b1a01056634b860081db015421b409b8bde026c831808b04e609642f590f306621ea434082730136)) (q (ReplayFast.packedGroup 6 0x3c6c7878030806f38ec73b8477010100c623b8c4e8037066416891e4802b001404882370b8217343148133002a0b44950806703d9005600a809100ae001411b860d01a2035403182090b96006c099815f0ab2155c02181990a52130426184a5015a1cd40be821b006100560488057000a08dc30680d101aa018c104801b0266057c2ab8043094226a42de821b002a00c4946817c80370014099815f0ab2155c06a80d10122006c25089a9094e08dc31485c10c12183401f902303961394033805700c607b499885bd0422049c344818480370014099815f01aa024401f8037003604e4006401b800a00dc068809101d2006a01bc0d10122109c020927f0c5200dc13b82690efd03a611b8a6d01b6183416c80e88037035401f813302be15642ab80910a521304006c73503d9001606a81e50332001402b813302be15642ab80d501a204d407184e504120034085817d0226006c10883510d52093a00dc0d104120354048801a826b0664002813302be04d407881390e6a02cc080415b8086024409fc307011605bc32b863b078502ce0688043084e084415880b3069e05748cc842507c626ea09cc5590aae080209ac199000a015c099815f01aa042c0be84bf0a51042e06a800d01a2082402180910d46084432b808b18720c1a006ce7902aa05c47dd40058266057c0cc816701aa034404881cb000a1b14364873503ca07b48bf8411084e010410882b126ae068c09a40058396075406a80d1008602448f284ad04120794002800d0037042c09c81e300363f3209cc01b1e39042e2c7829c803705540d9841b0d5238ec72a81e316c10036006801b000630e4057400581aa079406882090396059c04884110082084413693570df6001433f810a8267057c06a80d1008602440a6819903de056c208842700820844158923b03be19a41f18425080604cc0b382dd03460b040f28135800a042e08585a90d520a42002c645042a04fc09c8f1d1f9a0f5400241338086024433480a10116053402080d1056208440f780d500ae19a41f1842508064a1c91d86f90446038c05981e5021608ac0ff813502662b32111d28704824794a2481e5045605a40b883211c91077e0af8043033207bc0ad8091029a010491d80d10562109c2ac80d50006099425e91cf0be2491c11781df07264cc402b81e5061a3c74329863683df02440218308818f174c063928682b702440ad800303d9056e021819902be156406a80d1012219a40ad81ef25d62edc5c891cf0be2491c13f81e506762f120adc1990ab2155c0fa81f702b61ce2100c4bd10a507be06a81e50402038c16881ee8403057c2ab863900860664048866901aa07942ac849b04460b7406a81e50086024414a829b046a08041198ce684032df4100833b04f62a92119c0d503ca024411f8ad90ae608ca14dcd3b182a0b94670828d19b908d6279808f012211ec22c856b1016208c25986cf021e05b411a8233059a33e45138c9e846b33a456b886d18d108ce068808f08f6112409f8e191e3a385423a8540844713cc0478043012211ec02b8529046a054c0b7865709ca15ac41b8449101612e441186cf096a043c1ab823d02d20b947dc41ef8262015a0afc0b7005218e405b83b5105a0ef40acc425020302440f640b78abe0edc04e40a583aa0b82024c0b7044605d40ea81fb020202948ca84030df619cc0ac804900ae057c0238b8103fe3e6a05bc22302ea07540fd8101014a4654201805702b22e040998cc4814b07ec1118d4703f605d40ea8159038206d42c5810100ae088c5c0805f084e0db402084f3161231646b381ff016e10040f7879b0f1e205c49c808f192e03849428065014a3312111c1fb02ea07540ac828d16ea05d40ea810100ae04d4146842704460e2c5ec422383f61bec192815f83f605d40ea8159020201247e8410183f6040467e81fb0202167a098c2ab051a08d2080c17503aa056402b8743020208141058b890ce62a5a080c17503aa015c0ac83810e861d34080828d1aca359c5c08003183a0acc62c829b0cb234dc0e4901c820307540778b750006203433982231a8e2bec644813100ad01260af842700820e2c080804901bd05660de8175036a07042944031806207fc1194115822a43d4079811502b100be0d0855f09ca03c40174327a10643d42fc8e8683bf4bac0ef8668805f00ec473802e829f102c0a78912843308640c89108863b42840c890a4862f06447e6431380fa072c0f842198432446a187c08b25d619a2121c2d706ea3e120d7c08b048506060d7818121f50c36028813f04210c260a68236860f00c410281da835f06bc7c34301872e008210ec30d0439055e0f381cb02ad06be0d78f7c85fb0af4229866518290b8604c8192847f0bf46794099813205d20e1c4f7231505e600183ed272502660bc809900fa008421380911a06039420d81d68133024403e86290131029e8548689214d026603e802102ae109c06980910086079c0e1814d2356075c11f80a70132000c21a40a78122010c0a680a7081217848ce8666847f17c411f41c383ae058e35182a4813302645c682e11735055e03e802102c6433c21381750122058c0ab807d0386075c20a820721f5070e0bc817482c7058c0ab807d00420b44213807d0832070c5dd401fa326007a143c287003d017e02f801e85f7) (ReplayFast.packedGroup 6 0x2240e58659002b0054146800c814f08ec01f40a5884e03da051c0010389024e29481e70126027e000818d0369024e03385290126342404481d100020b9c0a187490cda095439782e903fe09f2049c0070002024c1cf839d04da158c020825505ae1aec548809d8e0600fa049c42710e202460cd8e828033066c73c4007800e00040e280070d0a00045368114800f1a1400080070122024c11c80d9046e43748878cd30031024e00082ac8123001c00082ad000e1a1411c80d914da08dc8878cd3214e1a640588709227901ae35690c08067000485886a9222d001e003866d00d600ca040c6a3005d01ae342800104720364536806b020e0204346944d2129020686f87092241001e342800104da000c04981cb00ae024403c80330472001c06c8a6d046e334c083873711a60ec41d7812706c61bbc438868d01023dd2019c00100661a7434f90a081231a1400086290121024e1368685000214a403881a7022e01f40e1862902da083c18980930d4a0c72049c00101963e0a048c3a3085a030434f86a521b502260008104810305dc1ba82e5023101b6000804880cf0004079406383223df202dd10b0002064487c4043a1f200fe0cd8e928077001401d81cb257100ee0008049000a00de29482e70e9207b2018c001203900be00090a0802b0c0c67e400d81de33ba004c00101bd001e02d8818800b05d4000c009000e029c0218091029a08dc01880290002038c00a80d30382010c0528005037a07d4124840b03ee066404e88c31b46292c01740058012001c4a380910002029402b8043000a06bc0a680310052038c00a80d30262010400680b3012618c40e0803f013e075c86181dd075602dc01d822a800f00c400a8043012200dc0034031801218e4018806700671a8c8524031810218e405640158002002400280430122035c0368031006607740ea8057046e172c4cf80150d461a2418a8df71bf6130a00ac043000a035c0188091000200240368033046e172c4cf81dd038200a405b800100860024036800501ae00cc0188091046e005425284bf029a075402b81d902fa07b402e927f02c100ce03180c28063064c03680010382002402181dd03aa00cc0188057014600a40f28295016e1a5c35484bf0c6d00ce0448031006501b6048806d0c52010c01b80c680db0244536800501ae03441698279018e17cc03640d1812219ec03680c780120a540338196800302440008a6d015a0244021814d046e0002059c0430122031a056c009014f029c35186972219022605980312181000600080890012065c05640b380621a5c89a40ad81124292000c0890002429201dc1a109c203c401d4001800201b40448009013f1a5c883408980020024033803f00db010c0489279000601b2033c00900ce022400386a902a9022634d800880cf0024018800900671aa434790c8801b17cc2f882650b7619a2000c009012245f40068031000200fc0199135227217c43819136807f1aa434790a880671a5c86390c10be21c0c86240318d121a8c34d90c2801b170400640018b82171403385c10b8a1bdc04885c50b82027c0198031033200fc1db83b5075e170c002804309be139c1d3862b016e00040fc899f089e20fc06b801300fe4f24048805722fa00241478947040a07fc5704031812245f400480430e9206340c7803101ca075c170866900ae0fa409386a90301019e0f386f6807f072c37b4033807e00cc0ac403f812200cc315840303d900ce2e185c10e9204b2018c163014d006e1e186d302a50026004809114da006c11380090122001400d803f006200cc044800701a606ac02b80672042400475b8ef9015a3fcc8f182630586173c7f440ada4d60b143da87cf0461022604880230cfd019e004803f0122010c00d8033000e08440ad86570006355a019ca6d006500c60048067004600c4040c09114d9019e00480910cfd00fe0048043012200de0a691aa8037024401b400980120844048801b0422024468180d30122353c01f841b1e2211dc854403fa04a11dc77c403383ca106c14a40318122010c170805701ca08440028031035e195a00dc1e500360a52018c09105c2015c108800501ca0a9432b918b02b50026006860d0012034c16c809100860534108800504720a64314807d00ae00c43bf81ed1872007c51981f50cad00c615e8c3f17da0e041514009808600342e5800501ae267c04882110062063c0ee814d001202dc0f68015831e0244021814d0b82173403384bd055d002604883b5002900060ee818f001600242278001016d00c6108800d0122182c01980c3007e106c07c4005812200c4002823680c71a5c1404005800a077406a8031007e030c20d80d101221824306828105b21a5c108831e806300140ee8030800b00140c780d500c6020410880c30d4609aa040c0050e920402031c1ef031e00c606a8192800b001404485cb01aa0244018823703c900c600280890b96010c8ec80d5014602440068295083600c435480378422340a018c0d501a23c7414a8091220a441c3518477042233b200dc41b1a05005641681ec801b024411b4005800a04cc0af85590aae024400a80f1003600c4272813901660032018c0d1012208dc306860901aa030c13582810c5a1a34018401b82be00540028091046e173400d40318502030c16c80370362))) (q (q (ReplayFast.packedGroup 6 0x83c02a8069043210544ce401180fa06840d58007000207540e5937d09ba4974107805500d243e420a823b0022096c1b34045808206ac2138071034e068402240838cba43e2022c773000e00040ea81cb05920b8c2a685d70b8e3c04a0d86fb0cda0aa41e4823b224901060008041011a075402080010396071404d80430df62f5c1c7808a808300040e580ab008a09540208f090085011600080ab000e1c6c38180b90086068c0d487b700a23de483180451d0d01060e580010156037c0708085013a099c081870f017206a497580af010601040548389072a1972054c1d5039605b4144810c813b075433684dd072a022a04dc001016e07540dc809b0cda02741ca84dd038902760ea809b0372022a04dc1b9011b05ec2eb81b48117071405c808b0e36137412a408b838a02e438d870f005a09543ef804280d706341734035806a05a4031403380661a9c350806a81030874a3a4033810200ca030c40b029e07e2028cfc903363952023c047033d013e7c186a91ec5011e18280ff03c100d618b8fc88043011c000804101be037402780210bde51dc21382390c4e172c05f40218002011c06f80dd009e00d4001808b07c6109c010800102ea0124212825f09ba4e6c2019421073d011e2138013a5c2004c0428769019e018404693e10152000c0458001027a113404183e304de0e5c028812303a2060c02381d90cda0954048809582864072048c2e90eba07fc56186d3158d011e0e886fb0002024402380428123000413b8143058d02361c88aea80c3018446b808c808f011c0ff8b530de62e02046c06125c2000431480bf0b86189a030d2e10026021406780cd011a1824030862900021aea030c00301160f8c15a8427084a01b41c983b909ba4e6c030408d8152000c00083e3011a173404889d1029a0a1403682bf04a90236046809187764c32046c3e311ae2742028c6090f55004e020808300020eb40708013000a097c213400f80da14a2005c1c500da06841b484d3006a02440e8800b001e03740f98063041e05fc034805124ce0cda028c1a10119002e0d08369006a01b4005819506d200d410780eb00a1002e0058041075902460d08369006a002c0ca8091238e025408f83ac812b068404884d30ee60144107409185aa068410784d300c6015c0bf8069011a046c5f3408d80da0d941d0406380c63de2034c069219901fe00080198032428202ac0010639012e01f8001215e3eac35f403f80021af44e586ba8057000403f9297006a11a417e400783960754003802b009600fc213808d034e01f4337816500aa089c11d4055a1b201548568415205101562138685012217dc304860b2226423c02a884121590246313921b0bde02749ca80b2811b001c0e5802b01221c3c056403f8396012c01580070c52083403e80910e1e00fa044c19b1ced012e00384270056072c000831d041e025437d823b0322442a015c04b005601f4051402b8096001c04484270396000404d80a300e2069c0d08077063a083c0348063012a02342a2854b0e9205ec78086bf0d7a23d41fc866b00561174441860f06cd02360e580a3034201dc0d38071084e0004060854d0aa63c0435f86bd11ea0fe40158883252a0d9a015c0010b9a0bfc9ff808d081219e40a38b8f005604ac05380bc818300040da409b80960224055804b0112001c0d3800100c60c74107809500d21c7c000809b0be21afa04dc4270002180c8338333014d025620a806983224342025c007084e07540e5809b034e068403e80950bda4e542f7809d0166012c0348bd7039902ce4ce8f8120da435c053c30b174902763a488d0813700040e581d5000e0224213822101c2037c0a180190122021420a809b035a03d404e81e9019a094418c8367052e029c0018b9105e1029e30e80010032024420a80e1011e037c21386850672059c68289430e4609544ce8305053e062ca0b86f7070626ec1bb81a507ea1b043f487eb08a206dc2ba87a70f9e1fc40e9821305de0bb4246878d050645143f681fd01ce06ea04ec0950bd617b412a82af042d026e00081d50396050c00c80070122105407080df010a023c213819d02960a1c0a08025007a026c1458b6707da098204dc00101c2052c06f80850282009401e822104ea092c3b44089800e0004044862901b600b403e814b0282014c07080df007a0fba044c007084e088400381cb0002028c0d381a100fa0c741078089019e080c0f890d10192105456d828d15ad02260c890d11f9a3f8c78e4007800206ac0d1809b000e036c0e24007813600040d5846d000206ac1ca81c5013602740ea80890356072c1068237007e05340038342813702740d581cb0286006404d838f0836029a056c6fb007d029e37d80a6813706ac0ea81cb015600640a1809d015a0e2420d809b0bd63ec4053409b8002019c00f84dd01360952056c09d03aa00040d181ab021a050c00c8255015a019c157841b013502b61cd85eb1f62189c20d860d133a04ec178409d83aa000404481ab034606a41cb839305760ae40e2810d04aa02b42f58fb1013902b600080df038a01040708085039e1442044c0ad072e00040d58393039623341c681d5016600fc04486590cda02de38182548167000431480b18cba0422056c001035606a43b981a3039602b40e2862901b6083413d80a6815b) (ReplayFast.packedGroup 6 0x27c04981271ef202d411e4013803601b4010801d0c5204a426e80250002025400c825500261824357862700ce1cbc20d85c31a0a005c34140138002037c0708021003a18a40948095004a0b2404f86bb03a200fc00880a1056e02e400f92010025008600580a2803b00940f380548013000400d80e10012001400d802500020214024852903ce0b9c04f82c90e9202bc2478027007a006402681ed0d76003427781c904aa0c9c8318f79062217a46cf40098012006e020800b0052000400e86bb0c12006c0108005004a004416f804905e614a401881e7013e00bc31385c3001a02fc0e4802307b64044229802b0742087c4dd402f800200a4005801d05be0bcc0178030803b002c014800703ce0b24018801d005f09cc0088001001a0724866401d800200a4005800705ce15140f382c90062027c0fd85eb004200140128011032a13747d8804b266e13c490e8845001a00e492f81c90746093484a841b2021006e01080250459002e0108029004a000435f800b03a21964116400b800200cc0028025009214a4173854503ce0b240148129013e1afc35e8021002201a400582190036008c684822915220e8438284f100f2054408e400b8066001401480010d7e012418e841b004a0044034852903ce04a416482e70a8a027c35e80210d0a00bc33684ef08522a1c02d84f1060a0c8c149801d00b2002c03c82ef02d61f340a891b102a61c2c07e822520cd00ce000820e804300a400280250002109c024852903ce01ac17a812903a2008403c933104e6158c0128127000200d4107821901220ac40a888e6804300cc0148005004a0004024852903ce04a417a802080670004024802500520014294806b032a4cdc17a81d1001600d2014c06d005200940028001006d00a6014805d004a015c0028001084e0124998852903ce027c16d812706ea158c16b8f80805301740128057000a000403280330c7200a4031804926620b7c04b852903ce027c16d82c905d601341eb804f0e7e011a032c07300f20044000825f14da031484a869721bd018e0f680418e920094020805480bb00140368025032a001c0f3809f266e0004314800b006a015a00fc025074201741ed401583920032008d3350022009402b401186fe0de41c08cab18e200440f3800100de06d2008c011105620843f9838106f232ac1bf8c710e360db400f85cd0ba604ac00a401f99fa018c0f68d03003e203431c8cf70a7e2b849b582fb038e33bc047879480c733f417b816700da33dc29f8ae107d60be467b8d05037e375a008c38119fa0de4655837f18e21c6c387836d002207b4681810f0dbe203467b807102920194570812f00c6164c6774071851e0f9c05d40658816091c6574063826e14fa030c65704e2000c09f402f8c5e00ba008c01100ab01b402a405d837a0182029c4711d1d00d601a820e801f001c0f382c8800f0014003800e809b00c430b8d3a8063014c00080f7009a07ec035803100e2074421382730722049c25d806280a703dc03881d10002013403581fb006202941c884bb024e014c0cd8f7880a701c40938e42809b000407b807100ed00c607b80710002001400b80490a520b9c0f385450042251435e800b243100860188145007e12ac010403180e2005c4f1402f8be20132012c005000f01c400881cb005e001c0d1800101c2037c042805d012a028c31480d9005a014c021807f017200f420a8025028208ea003c031002218a406c8a6d01b600bc0e580710002001c850804321ea4ae411d806505ca01d412b403180020714017c1a10106055c038801100020264003802300fa0b7c0d381ab0c5200c40bd82cb08ce119416480cf11b600bc107806300d2153405e84152836029a018c001002218a4038803101024bac03d40838132001c03e81ab000200443148031132a01c4103831f0cfe4462040c001002201240388031132a02040c6829f14260c3c336899d03b6447a040c001002218a4038807b83e243c2038c071002200042138397071a0c0431488cd016101c60e5800480cb191437992b907aa30da006c00d00ca3224213839117b101965ec806d00220c140068001000a14a4035812715f6350c02b80ff0db20dfc00e8f6d071609cc65e825500f619b44c18b74803b0004031400d80da33bc00e82cf0022015c5ba8205001a2bec1e9838100e200142798d430e8622cc07d892306d635443c8806504ce4e7c32c83410fb2019c60b8c890d9e0c6a006c01d11b2003200ec00d04ce007400881d1000233bc6968afb182e082c5ce81030f1a1e445ba91451046515c6a381fb1a864c1c4c286cf021e322200ec01103a200040c6801d001a33bc6968b75040a01c409292eb05ce350c07a805f0ad6061a03bc04900a901c61fd8b7480ab14a40024045800201240228a6d002214a409040458e92010600082e6802300040ba81d50396001c02081ab034e01f403b8427008a004413392eb00aa0aa412e4055800205e417b86fb010500460e58041000206ac213807d000e0154008807117ae0204870870321c5020638d870f224901c6034871b043101560ea8001008206ac213807700fa069c00381cb0cda044402a9063010219b45eb807121c61c6c89240718cda01c465090e10e862672038c709206642d40388f8480ab109c02a4071882a029a02ac66d0002)) (q (ReplayFast.packedGroup 4 0x22001c007004229b411b800f029a000400d81150032002c13680030e921c9c2e5802500ae00740118d03012a037c1058633133e094c02f93490c49002e0028007004229b411b800f029a0004009800b04e604542e6802d004a015c00e809f009200ec3738391024e024c121400b884e002a004c02500ae000400480e08017001c0f640098012037a003c001000e002c0e24009817206240b9817f00a21cac72140078026007400280250002006c04f80110172001c0ec80170012158c17a8391012a09540e8809103d6139c38180428013005c002800703b2135400a86af0026000400d8025002202e41348019003a027c34284f300120a4c15381d1009a0034097801f048a106c20994810839007e000801905de1f2c34091d5064e07240768088801b009400a80130002006c00880b904d21abc00482a703a2014404a8171001a014c7434017802a1abc00980010036004405c82690d0a007400180870011005601280550036019c00086bb0026009400880b904de007404f800503b2011400a856305ea0e4451b80e104aa074424780930e5e011c7bc4015800a076400d80010026004405c826f003a1a1400b8305003e0b2400a804c803f006c00080670032418c12c82a1044a1eb43e782ef0836025200bc01b00020094002822d003a) (q (ReplayFast.packedGroup 1 0x40038057004208dc007814d001609b400d8067000600140308094800b006c0058005000e008411b800f029a1734009802d00024bac4698095248e) (ReplayFast.packedGroup 0 0x4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30716 : (runProg 6 (evenMask 217) (s30716,get4 s30716 0) p30716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h20 h34 h35 h60 h63 h64 h72 h80 h88 h98 h100 h103 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s30716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R (R (R (R Z7424 u34 34) u80 80) u88 88) u98 98),(R u1 Z3 1)⟩,⟨Z780,Z4930,Z780,Z780⟩,⟨(R u29 Z1567 29),(R Z5454 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R Z6488 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4078,Z7581,(R u1 Z195 1)⟩,⟨Z1042,(R Z5057 u20 20),Z1042,Z1042⟩,⟨Z2033,Z5623,Z2033,Z2033⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6827 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z476,(R Z4270 u20 20),(R (R Z7751 u34 34) u98 98),Z476⟩,⟨(R u93 Z1299 93),Z5174,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2249,Z5748,Z2249,Z2249⟩,⟨(R Z3051 u127 127),Z7082,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z578,Z4534,Z578,Z578⟩,⟨(R u60 Z1432 60),(R (R Z5302 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2361 109),Z6024,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3422,(R (R Z7254 u34 34) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R (R (R Z7447 u34 34) u80 80) u98 98),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4964,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5504,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6554 u34 34) u98 98),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4124,(R (R (R Z7644 u34 34) u88 88) u98 98),(R u72 Z285 72)⟩,⟨Z1108,(R Z5077 u20 20),Z1108,Z1108⟩,⟨(R u109 Z2110 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2854 64),Z6879,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z504,Z4328,Z7812,Z504⟩,⟨Z1343,(R Z5202 u20 20),Z1343,Z1343⟩,⟨Z2275,(R Z5781 u100 100),Z2275,Z2275⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7133 u34 34) u98 98),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z600,(R (R (R Z4586 u63 63) u100 100) u127 127),Z600,Z600⟩,⟨(R Z1464 u124 124),(R Z5334 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2435,(R (R Z6132 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3465,(R Z7301 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3774,(R Z7484 u80 80),(R Z87 u98 98)⟩,⟨Z936,Z4991,Z936,Z936⟩,⟨(R u35 Z1827 35),Z5540,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2754,Z6753,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z329 72),Z4164,(R Z7673 u88 88),(R u72 Z329 72)⟩,⟨(R Z1147 u88 88),Z5118,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2174,(R (R Z5692 u63 63) u127 127),Z2174,Z2174⟩,⟨Z2893,(R Z6971 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z541,Z4388,Z541,Z541⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨(R u45 Z2312 45),(R Z5819 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7191 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4670 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5369 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7346,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,Z7517,(R u65 Z128 65)⟩,⟨Z1017,(R Z5017 u100 100),Z1017,Z1017⟩,⟨Z1960,Z5587,Z1960,Z1960⟩,⟨Z2780,(R (R Z6781 u80 80) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4212,Z7709,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1205,(R (R Z5147 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2219,Z5719,Z2219,Z2219⟩,⟨Z2989,Z7024,Z2989,Z2989⟩⟩,⟨⟨Z562,Z4454,Z562,Z562⟩,⟨Z1407,Z5264,Z1407,Z1407⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨Z3337,(R Z7227 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z724,(R Z4905 u20 20),Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5406 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z6410 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7395,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7429 u80 80) u88 88),(R u65 Z19 65)⟩,⟨Z787,(R Z4937 u20 20),Z787,Z787⟩,⟨(R u93 Z1590 93),(R Z5466 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z6527,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4088,(R (R Z7592 u34 34) u98 98),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z5064,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2042,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2042,Z2042⟩,⟨(R u64 Z2842 64),(R (R Z6841 u34 34) u98 98),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z489,(R Z4278 u20 20),(R (R Z7756 u34 34) u98 98),Z489⟩,⟨Z1316,(R (R Z5182 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2253,(R Z5756 u100 100),Z2253,Z2253⟩,⟨(R u60 Z3056 60),Z7088,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z582,Z4546,Z582,Z582⟩,⟨Z1442,(R (R Z5312 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2365 109),(R Z6055 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3434,Z7279,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R (R Z7451 u34 34) u80 80) u98 98),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z4968,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5516,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z6564 u34 34) u98 98),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4132,(R (R (R Z7648 u34 34) u88 88) u98 98),(R u72 Z289 72)⟩,⟨Z1117,(R (R (R Z5087 u20 20) u63 63) u127 127),Z1117,Z1117⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2858 64),(R Z6905 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z509,Z4336,Z7819,Z509⟩,⟨Z1349,Z5209,Z1349,Z1349⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5792 u103 103),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7159,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z607,Z4608,Z607,Z607⟩,⟨(R u29 Z1479 29),(R Z5345 u20 20),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u64 Z2455 64),Z6156,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3488,Z7307,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3799,Z7494,(R u35 (R u1 Z92 1) 35)⟩,⟨Z962,(R (R Z5001 u63 63) u127 127),Z962,Z962⟩,⟨(R u45 Z1873 45),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6761,Z2763,Z2763⟩⟩,⟨⟨Z340,Z4174,(R Z7678 u88 88),Z340⟩,⟨Z1158,(R (R Z5126 u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z2183 u98 98),Z5703,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2933 113),(R Z6979 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,(R (R Z4418 u63 63) u127 127),Z545,Z545⟩,⟨Z1388,(R Z5248 u100 100),Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R Z5830 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3280 64),(R Z7196 u80 80),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z684,(R (R Z4692 u63 63) u127 127),Z684,Z684⟩,⟨(R u93 Z1497 93),(R (R Z5375 u20 20) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z6306 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3543,(R (R Z7354 u34 34) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3881,(R (R Z7526 u34 34) u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1024,Z5027,Z1024,Z1024⟩,⟨(R Z1973 u98 98),(R Z5600 u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2784,(R Z6786 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),Z4234,Z7716,(R u65 Z434 65)⟩,⟨(R Z1223 u20 20),(R Z5153 u100 100),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2236 u99 99),(R Z5726 u103 103),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2994 u124 124),Z7047,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z566,Z4470,Z566,Z566⟩,⟨Z1411,(R Z5275 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2333 45),Z5864,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R Z7234 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z745,(R Z4911 u100 100),Z745,Z745⟩,⟨(R u93 Z1531 93),(R (R (R Z5417 u20 20) u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3581,(R (R (R Z7401 u34 34) u80 80) u98 98),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R Z7436 u80 80),(R u65 Z23 65)⟩,⟨Z796,(R Z4941 u20 20),Z796,Z796⟩,⟨Z1606,Z5476,Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z4102,Z7614,Z267⟩,⟨Z1091,Z5068,Z1091,Z1091⟩,⟨Z2070,(R (R Z5637 u63 63) u127 127),Z2070,Z2070⟩,⟨Z2846,(R (R Z6845 u34 34) u98 98),Z2846,Z2846⟩⟩,⟨⟨Z496,(R Z4306 u20 20),(R (R Z7763 u34 34) u98 98),Z496⟩,⟨Z1327,(R (R Z5192 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2257,(R (R Z5763 u100 100) u103 103),Z2257,Z2257⟩,⟨(R u60 Z3060 60),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z588,(R Z4556 u100 100),Z588,Z588⟩,⟨Z1450,(R Z5318 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3454,Z7290,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7464 u80 80),(R u1 Z41 1)⟩,⟨Z922,(R (R Z4978 u63 63) u127 127),Z922,Z922⟩,⟨(R u35 Z1773 35),(R Z5524 u103 103),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2713 113),Z6660,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4142,(R Z7662 u88 88),Z300⟩,⟨Z1131,(R (R Z5101 u63 63) u127 127),Z1131,Z1131⟩,⟨Z2152,(R Z5667 u100 100),Z2152,Z2152⟩,⟨Z2869,(R Z6932 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z513,Z4354,Z7828,Z513⟩,⟨Z1356,Z5220,Z1356,Z1356⟩,⟨(R u45 Z2298 45),Z5800,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,Z7177,Z3183,Z3183⟩⟩,⟨⟨(R Z614 u80 80),(R Z4624 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5353 u20 20) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u128 128),Z6212,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3498,Z7313,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R Z7501 u88 88),(R u1 Z102 1)⟩,⟨Z970,Z5006,Z970,Z970⟩,⟨Z1924,(R Z5564 u103 103),Z1924,Z1924⟩,⟨Z2770,(R Z6767 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4188 u63 63) u127 127),(R (R Z7691 u34 34) u98 98),(R u72 Z383 72)⟩,⟨Z1191,(R (R Z5137 u63 63) u127 127),Z1191,Z1191⟩,⟨(R Z2187 u98 98),(R (R Z5709 u100 100) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z2950 60),(R (R Z6994 u34 34) u98 98),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z551,(R Z4430 u100 100),Z551,Z551⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨(R u109 Z2320 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3284 64),Z7202,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z695,(R (R Z4708 u63 63) u127 127),Z695,Z695⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z6318 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3550,(R (R Z7360 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4056,Z7547,(R u72 Z172 72)⟩,⟨Z1031,Z5036,Z1031,Z1031⟩,⟨(R u35 Z1983 35),(R (R Z5607 u63 63) u127 127),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2797,(R (R Z6796 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u63 63) u127 127),(R (R Z7742 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1254,Z5158,Z1254,Z1254⟩,⟨(R Z2241 u99 99),Z5732,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2999,(R Z7068 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z570,(R (R Z4512 u63 63) u127 127),Z570,Z570⟩,⟨Z1416,(R (R Z5284 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u45 Z2337 45),Z5980,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨Z750,(R (R Z4920 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3593,(R (R Z7411 u80 80) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7441 u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4952,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1625 64),Z5490,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u60 Z2645 60),(R (R Z6547 u34 34) u98 98),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z276 72),Z4114,(R Z7637 u88 88),(R u72 Z276 72)⟩,⟨Z1099,(R Z5073 u20 20),Z1099,Z1099⟩,⟨(R (R Z2077 u100 100) u103 103),Z5645,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2850,Z6865,Z2850,Z2850⟩⟩,⟨⟨Z500,Z4316,Z7804,Z500⟩,⟨Z1332,(R Z5196 u20 20),Z1332,Z1332⟩,⟨(R u60 Z2261 60),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7122,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z593,(R Z4570 u100 100),Z593,Z593⟩,⟨Z1460,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1460,Z1460⟩,⟨(R u109 Z2409 109),(R Z6110 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,(R Z7296 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7471 u80 80),(R u65 Z64 65)⟩,⟨Z931,Z4982,Z931,Z931⟩,⟨(R u35 Z1823 35),(R Z5532 u100 100),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2734,Z6696,Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),(R Z4152 u100 100),(R Z7668 u88 88),(R Z321 u8 8)⟩,⟨(R Z1142 u88 88),Z5113,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2160 u34 34),(R Z5682 u103 103),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6941 u80 80),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4366 u63 63) u127 127),Z7838,Z531⟩,⟨Z1360,Z5224,Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u128 128),Z7185,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5364 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6246 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3505,(R (R (R Z7333 u34 34) u88 88) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7509 u88 88),(R u65 Z116 65)⟩,⟨Z983,(R (R Z5011 u63 63) u127 127),Z983,Z983⟩,⟨(R Z1947 u34 34),(R (R Z5576 u63 63) u127 127),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2774,Z6774,Z2774,Z2774⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4196,(R (R Z7695 u34 34) u98 98),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1197 u88 88),Z5141,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u35 Z2198 35),(R Z5715 u100 100),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u60 Z2962 60),Z7011,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z557,(R Z4438 u103 103),Z557,Z557⟩,⟨Z1400,(R Z5260 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2324 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4720 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R Z6334 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,Z7381,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4066,Z7561,(R u72 Z179 72)⟩,⟨(R Z1038 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2001,(R Z5615 u100 100),Z2001,Z2001⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z6819 u34 34) u88 88) u98 98),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z471,(R Z4258 u20 20),(R (R Z7746 u34 34) u98 98),Z471⟩,⟨(R u93 Z1286 93),(R Z5168 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2245 60),Z5739,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7072 u34 34) u80 80) u98 98),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z574,(R Z4524 u103 103),Z574,Z574⟩,⟨(R u60 Z1423 60),Z5294,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2357 109),(R (R Z5992 u34 34) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R (R Z7249 u34 34) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R Z773 u80 80),Z4926,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R Z6479 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,(R Z7419 u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R (R Z7426 u80 80) u88 88),(R u1 Z8 1)⟩,⟨Z781,Z4932,Z781,Z781⟩,⟨(R u93 Z1580 93),Z5455,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z6494 u34 34) u98 98),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z218,Z4080,(R (R Z7589 u34 34) u98 98),Z218⟩,⟨(R u29 Z1044 29),Z5059,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2035,(R (R Z5624 u63 63) u127 127),Z2035,Z2035⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6829 u34 34) u98 98),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4272 u20 20),(R (R Z7752 u34 34) u98 98),Z478⟩,⟨Z1304,Z5176,Z1304,Z1304⟩,⟨(R u60 Z2250 60),(R (R Z5749 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7083 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨(R Z1434 u20 20),(R (R Z5306 u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2362 109),Z6030,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R (R (R Z7448 u34 34) u80 80) u98 98),(R u65 Z32 65)⟩,⟨Z883,(R (R Z4965 u63 63) u127 127),Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5505 u63 63) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2676 u124 124),(R (R Z6556 u34 34) u98 98),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4126 u20 20),(R (R (R Z7645 u34 34) u88 88) u98 98),(R u72 Z286 72)⟩,⟨Z1111,(R (R Z5078 u20 20) u100 100),Z1111,Z1111⟩,⟨(R u109 Z2115 109),(R Z5653 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2855 64),Z6895,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z506,(R Z4330 u100 100),Z7813,Z506⟩,⟨Z1346,(R Z5204 u20 20),Z1346,Z1346⟩,⟨Z2281,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2281,Z2281⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7152,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z601,(R (R (R Z4588 u63 63) u100 100) u127 127),Z601,Z601⟩,⟨(R Z1465 u124 124),(R (R (R Z5339 u20 20) u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u64 Z2447 64),Z6138,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3467,(R Z7302 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7489 u88 88),Z88⟩,⟨(R Z958 u20 20),Z4993,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u35 Z1828 35),(R (R Z5541 u63 63) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2757,(R (R Z6754 u34 34) u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z331 72),Z4166,(R Z7674 u88 88),(R u72 Z331 72)⟩,⟨Z1148,Z5120,Z1148,Z1148⟩,⟨Z2175,Z5693,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,(R Z4390 u103 103),Z542,Z542⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R (R Z7192 u34 34) u80 80) u98 98),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4672 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5371 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R (R Z6256 u34 34) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3534,Z7347,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3877,(R (R Z7523 u34 34) u98 98),(R Z139 u99 99)⟩,⟨Z1018,(R Z5019 u100 100),Z1018,Z1018⟩,⟨Z1966,Z5593,Z1966,Z1966⟩,⟨Z2781,(R Z6782 u80 80),Z2781,Z2781⟩⟩,⟨⟨Z406,(R Z4216 u100 100),Z7710,Z406⟩,⟨Z1210,(R (R Z5149 u100 100) u103 103),Z1210,Z1210⟩,⟨Z2221,Z5721,Z2221,Z2221⟩,⟨Z2990,Z7028,Z2990,Z2990⟩⟩,⟨⟨Z563,Z4462,Z563,Z563⟩,⟨Z1408,(R (R Z5267 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R Z7230 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z729,Z4907,Z729,Z729⟩,⟨(R u93 Z1528 93),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R Z6412 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R Z7398 u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R (R Z7430 u80 80) u88 88),(R u65 Z20 65)⟩,⟨Z789,(R Z4938 u20 20),Z789,Z789⟩,⟨(R u93 Z1591 93),(R Z5468 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4094,(R (R Z7593 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),(R Z5065 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,Z5632,Z2044,Z2044⟩,⟨Z2843,(R (R Z6842 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨Z491,(R Z4286 u20 20),(R (R Z7757 u34 34) u98 98),Z491⟩,⟨Z1321,(R (R Z5186 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u60 Z2254 60),(R Z5759 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7089,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z583,Z4548,Z583,Z583⟩,⟨Z1444,(R Z5313 u20 20),Z1444,Z1444⟩,⟨Z2382,(R (R Z6062 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3437,Z7280,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z7461 u80 80),(R u1 Z37 1)⟩,⟨Z908,(R Z4969 u100 100),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5517,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2680 u100 100) u124 124),Z6608,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z290,Z4136,(R (R (R Z7649 u34 34) u88 88) u98 98),Z290⟩,⟨Z1119,Z5088,Z1119,Z1119⟩,⟨(R u109 Z2128 109),(R (R Z5662 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2859,(R (R Z6907 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z510,(R Z4338 u103 103),Z7820,Z510⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5794 u103 103),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7161,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z611,Z4616,Z611,Z611⟩,⟨(R u29 Z1481 29),(R Z5350 u20 20),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2457,Z6190,Z2457,Z2457⟩,⟨Z3489,(R Z7308 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,Z7495,(R u1 Z99 1)⟩,⟨Z967,(R Z5002 u100 100),Z967,Z967⟩,⟨(R u45 Z1879 45),(R (R Z5558 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2764,(R Z6764 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z343,Z4176,(R Z7683 u88 88),Z343⟩,⟨Z1160,Z5127,Z1160,Z1160⟩,⟨(R Z2184 u98 98),(R (R Z5704 u63 63) u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2934 113),(R (R Z6982 u34 34) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4422,Z546,Z546⟩,⟨Z1390,(R Z5250 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2317 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7197 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z692,Z4702,Z692,Z692⟩,⟨(R u93 Z1499 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z6307 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3545,(R (R Z7355 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4050,(R (R Z7527 u34 34) u98 98),(R Z165 u20 20)⟩,⟨Z1025,(R (R Z5028 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨Z2785,(R Z6788 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),Z4236,Z7719,(R u65 Z440 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5155 u100 100),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2237 u99 99),(R Z5727 u103 103),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2995 u124 124),Z7050,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z567,(R Z4476 u100 100),Z567,Z567⟩,⟨Z1412,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R Z7235 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z746,Z4912,Z746,Z746⟩,⟨(R u93 Z1532 93),(R Z5423 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3583,(R Z7405 u80 80),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7437 u80 80),(R u65 Z24 65)⟩,⟨(R Z802 u8 8),(R (R Z4942 u20 20) u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u64 Z1621 64),Z5479,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2616 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4104,(R (R (R Z7633 u34 34) u88 88) u98 98),(R Z268 u8 8)⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨(R u72 Z2071 72),Z5638,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2847,(R (R Z6846 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z497,(R (R (R Z4310 u20 20) u63 63) u127 127),(R (R Z7764 u34 34) u98 98),Z497⟩,⟨Z1328,(R Z5193 u20 20),Z1328,Z1328⟩,⟨(R u60 Z2258 60),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3061 60),(R Z7111 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z589,(R (R Z4558 u100 100) u103 103),Z589,Z589⟩,⟨Z1451,(R (R Z5319 u20 20) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2393 45),Z6092,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3455,(R Z7293 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7465 u80 80),(R u1 Z43 1)⟩,⟨Z923,Z4979,Z923,Z923⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5527,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2714 113),Z6668,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,Z4146,(R Z7663 u88 88),Z314⟩,⟨Z1139,Z5104,Z1139,Z1139⟩,⟨(R Z2157 u34 34),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2872,(R (R Z6934 u80 80) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z518,Z4356,Z7830,Z518⟩,⟨Z1357,(R (R Z5221 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u45 Z2299 45),(R (R Z5801 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z7181,Z3202,Z3202⟩⟩,⟨⟨(R Z616 u80 80),(R Z4632 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5359 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2483 u80 80),Z6222,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3500,(R Z7320 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3830,(R (R (R Z7502 u34 34) u88 88) u98 98),(R u35 (R u1 Z103 1) 35)⟩,⟨Z971,Z5007,Z971,Z971⟩,⟨Z1940,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1940,Z1940⟩,⟨Z2771,Z6768,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z386 72),(R Z4190 u20 20),(R (R Z7692 u34 34) u98 98),(R u72 Z386 72)⟩,⟨Z1193,(R Z5138 u100 100),Z1193,Z1193⟩,⟨(R Z2188 u98 98),(R Z5710 u100 100),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z2958 60),(R (R Z6995 u34 34) u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z554,(R Z4432 u100 100),Z554,Z554⟩,⟨Z1394,(R (R Z5257 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z5838,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z7203 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z696,Z4714,Z696,Z696⟩,⟨(R u29 Z1503 29),(R (R Z5382 u20 20) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),(R Z6319 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,Z7373,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4058 u20 20),Z7548,(R u72 Z173 72)⟩,⟨Z1035,Z5037,Z1035,Z1035⟩,⟨(R u35 Z1984 35),(R Z5608 u100 100),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2810,Z6801,Z2810,Z2810⟩⟩,⟨⟨Z455,(R (R Z4252 u63 63) u127 127),(R (R Z7743 u34 34) u98 98),Z455⟩,⟨(R u29 Z1255 29),Z5161,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,Z5734,Z2242,Z2242⟩,⟨(R u60 Z3009 60),(R Z7069 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z571,(R Z4514 u100 100),Z571,Z571⟩,⟨(R u60 Z1417 60),(R Z5288 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2338 45),(R Z5984 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩,⟨⟨Z767,(R Z4921 u20 20),Z767,Z767⟩,⟨(R u93 Z1536 93),Z5436,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3594,(R (R (R Z7413 u34 34) u80 80) u98 98),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7442 u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),(R (R Z5493 u63 63) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2651 u20 20),(R (R Z6548 u34 34) u98 98),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4118 u63 63) u127 127),(R Z7638 u88 88),(R u72 Z277 72)⟩,⟨Z1101,(R Z5074 u20 20),Z1101,Z1101⟩,⟨Z2083,(R (R Z5646 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z6867,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z501,Z4318,Z7805,Z501⟩,⟨Z1333,(R Z5197 u20 20),Z1333,Z1333⟩,⟨(R u60 Z2262 60),(R Z5774 u100 100),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7130 u34 34) u98 98),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z594,(R Z4572 u100 100),Z594,Z594⟩,⟨(R Z1461 u124 124),(R Z5329 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,(R (R (R Z7297 u34 34) u80 80) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7474 u80 80),(R u65 Z66 65)⟩,⟨Z932,(R Z4983 u103 103),Z932,Z932⟩,⟨(R u35 Z1824 35),Z5533,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2748,(R (R Z6738 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨(R Z323 u8 8),Z4156,(R Z7669 u88 88),(R Z323 u8 8)⟩,⟨(R Z1143 u88 88),(R (R Z5114 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2162 u34 34),(R Z5683 u103 103),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6948,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z532,(R (R Z4368 u63 63) u127 127),Z7840,Z532⟩,⟨Z1368,(R Z5227 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2304 45),(R (R Z5813 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3208 u128 128),(R Z7188 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4652,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5366 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6247 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3506,(R Z7337 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R (R Z7512 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z985,(R (R Z5013 u100 100) u103 103),Z985,Z985⟩,⟨Z1948,(R (R Z5580 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2775,Z6775,Z2775,Z2775⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4200,Z7706,(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1198 u88 88),Z5142,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u35 Z2209 35),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2965,Z7012,Z2965,Z2965⟩⟩,⟨⟨Z559,Z4442,Z559,Z559⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z5848,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,Z7212,Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4730 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5401 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R (R Z6362 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3568,Z7383,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z181,Z4070,(R Z7567 u88 88),Z181⟩,⟨Z1039,(R (R Z5050 u63 63) u127 127),Z1039,Z1039⟩,⟨Z2030,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2030,Z2030⟩,⟨(R Z2835 u127 127),(R Z6824 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z472,(R Z4260 u20 20),(R (R Z7748 u34 34) u98 98),Z472⟩,⟨(R u93 Z1287 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2246,Z5741,Z2246,Z2246⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7076 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4528,Z575,Z575⟩,⟨Z1425,Z5296,Z1425,Z1425⟩,⟨(R u109 Z2358 109),Z6008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3384,(R (R Z7250 u34 34) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z774 u80 80),(R Z4927 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5444 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6480 u88 88),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3614,(R Z7420 u80 80),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R (R Z7427 u80 80) u88 88),(R u1 Z12 1)⟩,⟨Z783,Z4933,Z783,Z783⟩,⟨(R u93 Z1581 93),Z5460,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R (R Z6496 u34 34) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4082 u100 100),(R (R Z7590 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z5062,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2036,(R Z5627 u103 103),Z2036,Z2036⟩,⟨Z2840,Z6832,Z2840,Z2840⟩⟩,⟨⟨Z486,(R (R Z4274 u20 20) u100 100),(R (R Z7754 u34 34) u98 98),Z486⟩,⟨Z1307,(R (R Z5177 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2251,(R (R Z5752 u63 63) u127 127),Z2251,Z2251⟩,⟨(R u60 Z3054 60),Z7084,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z580,Z4538,Z580,Z580⟩,⟨Z1440,Z5308,Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6046,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3432,Z7269,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R (R Z7449 u34 34) u80 80) u98 98),(R u65 Z34 65)⟩,⟨(R Z904 u20 20),Z4966,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5508 u63 63) u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2677 u100 100),(R (R Z6558 u34 34) u98 98),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4128 u20 20),(R (R (R Z7646 u34 34) u88 88) u98 98),(R u72 Z287 72)⟩,⟨Z1114,(R Z5081 u20 20),Z1114,Z1114⟩,⟨(R u109 Z2116 109),(R Z5655 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2856,(R Z6902 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z507,(R Z4332 u100 100),Z7815,Z507⟩,⟨Z1347,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1347,Z1347⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z5785 u63 63) u100 100) u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7154,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z605,(R Z4592 u103 103),Z605,Z605⟩,⟨(R u29 Z1473 29),(R Z5341 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2453,Z6148,Z2453,Z2453⟩,⟨Z3469,(R Z7303 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,Z7490,(R u1 Z90 1)⟩,⟨(R Z959 u20 20),(R Z4994 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,(R Z5546 u100 100),Z1837,Z1837⟩,⟨Z2760,Z6757,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z332 72),Z4170,(R Z7675 u88 88),(R u72 Z332 72)⟩,⟨Z1154,Z5121,Z1154,Z1154⟩,⟨Z2178,(R (R Z5697 u63 63) u127 127),Z2178,Z2178⟩,⟨(R u113 Z2927 113),(R Z6974 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,(R Z4392 u103 103),Z543,Z543⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R Z5824 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3278 64),(R Z7194 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R u93 Z1495 93),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6272,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,Z7349,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R (R Z7524 u34 34) u98 98),Z141⟩,⟨Z1019,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1019,Z1019⟩,⟨(R Z1971 u98 98),(R (R Z5597 u63 63) u127 127),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2782,(R (R (R Z6783 u34 34) u80 80) u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),(R Z4224 u103 103),Z7712,(R u1 Z408 1)⟩,⟨Z1216,(R Z5150 u100 100),Z1216,Z1216⟩,⟨Z2222,(R (R Z5724 u63 63) u127 127),Z2222,Z2222⟩,⟨Z2991,(R Z7038 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z564,(R (R Z4466 u63 63) u127 127),Z564,Z564⟩,⟨Z1409,(R (R Z5269 u100 100) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R (R Z5859 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3341,(R Z7232 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z741,Z4909,Z741,Z741⟩,⟨(R u93 Z1529 93),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),Z6418,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R (R Z7399 u80 80) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7431 u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z790,(R Z4939 u20 20),Z790,Z790⟩,⟨(R u93 Z1593 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z4098,(R (R Z7594 u34 34) u98 98),Z244⟩,⟨(R u93 Z1082 93),Z5066,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2054 u8 8),Z5633,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2844,(R (R Z6843 u34 34) u98 98),Z2844,Z2844⟩⟩,⟨⟨Z492,(R Z4294 u20 20),(R (R Z7759 u34 34) u98 98),Z492⟩,⟨Z1322,Z5188,Z1322,Z1322⟩,⟨Z2255,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2255,Z2255⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7092,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z584,(R (R Z4550 u63 63) u127 127),Z584,Z584⟩,⟨Z1445,(R Z5316 u20 20),Z1445,Z1445⟩,⟨(R u45 Z2383 45),(R (R Z6064 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,Z7281,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7462 u80 80),(R u1 Z38 1)⟩,⟨Z920,Z4970,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z6614,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,Z4138,(R (R (R Z7650 u34 34) u88 88) u98 98),Z291⟩,⟨Z1120,Z5093,Z1120,Z1120⟩,⟨Z2133,(R (R Z5664 u100 100) u103 103),Z2133,Z2133⟩,⟨(R u64 Z2860 64),Z6912,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z511,(R Z4340 u103 103),Z7821,Z511⟩,⟨Z1354,Z5213,Z1354,Z1354⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3158,Z7168,Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4618 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2466,(R (R Z6194 u34 34) u98 98),Z2466,Z2466⟩,⟨Z3491,Z7309,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,Z7498,(R u1 Z100 1)⟩,⟨Z968,(R Z5004 u103 103),Z968,Z968⟩,⟨(R u109 Z1906 109),(R Z5560 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6765,Z2768,Z2768⟩⟩,⟨⟨(R Z352 u103 103),Z4182,(R (R Z7689 u34 34) u98 98),(R Z352 u103 103)⟩,⟨Z1167,Z5132,Z1167,Z1167⟩,⟨Z2185,(R (R Z5707 u63 63) u127 127),Z2185,Z2185⟩,⟨Z2942,Z6986,Z2942,Z2942⟩⟩,⟨⟨Z548,Z4426,Z548,Z548⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R Z5833 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7198 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z693,(R (R Z4705 u63 63) u127 127),Z693,Z693⟩,⟨Z1500,(R (R Z5377 u20 20) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R (R (R Z6310 u34 34) u80 80) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3546,(R (R Z7356 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4052,(R (R Z7528 u34 34) u98 98),(R (R Z166 u8 8) u20 20)⟩,⟨Z1029,(R Z5032 u103 103),Z1029,Z1029⟩,⟨(R Z1975 u98 98),Z5603,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2786,(R Z6789 u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z441 65),Z4240,Z7723,(R u65 Z441 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z5156 u63 63) u100 100) u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2239 u99 99),(R Z5728 u103 103),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2996 u124 124),(R Z7053 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z568,Z4494,Z568,Z568⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,(R (R Z7238 u34 34) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z747,Z4916,Z747,Z747⟩,⟨(R u93 Z1533 93),Z5427,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),Z6444,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,(R Z7406 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7438 u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4947 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1623,(R (R Z5480 u63 63) u127 127),Z1623,Z1623⟩,⟨(R Z2626 u99 99),(R (R Z6545 u34 34) u98 98),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z270 u8 8),Z4106,(R Z7635 u88 88),(R Z270 u8 8)⟩,⟨Z1096,Z5071,Z1096,Z1096⟩,⟨(R u72 Z2072 72),Z5641,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u64 Z2848 64),Z6859,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z498,(R (R (R Z4312 u20 20) u63 63) u127 127),Z7801,Z498⟩,⟨Z1329,(R Z5194 u20 20),Z1329,Z1329⟩,⟨(R u60 Z2259 60),(R Z5769 u100 100),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3062 60),(R Z7114 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z590,(R (R Z4560 u100 100) u103 103),Z590,Z590⟩,⟨Z1453,(R Z5323 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2395 45),Z6096,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3456,(R Z7294 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7468 u80 80),(R u65 Z62 65)⟩,⟨Z926,Z4980,Z926,Z926⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5530,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z317,Z4148,(R Z7664 u88 88),Z317⟩,⟨Z1140,(R Z5107 u103 103),Z1140,Z1140⟩,⟨(R Z2158 u34 34),Z5678,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2878,(R Z6935 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z519,Z4362,Z7833,Z519⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R u45 Z2300 45),Z5805,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3205 u128 128),Z7182,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4636 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6235 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3501,Z7321,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3854,(R Z7505 u88 88),(R u35 (R u1 Z104 1) 35)⟩,⟨Z972,Z5008,Z972,Z972⟩,⟨(R Z1945 u34 34),Z5567,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2772,(R (R Z6769 u34 34) u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z392 72),(R Z4192 u20 20),(R (R Z7693 u34 34) u98 98),(R u72 Z392 72)⟩,⟨(R Z1195 u88 88),Z5139,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R Z5712 u100 100),Z2189,Z2189⟩,⟨(R u60 Z2959 60),(R (R Z6996 u34 34) u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z555,Z4434,Z555,Z555⟩,⟨Z1395,(R Z5258 u100 100),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z5841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7205 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z714,Z4716,Z714,Z714⟩,⟨(R u29 Z1505 29),(R (R (R Z5389 u20 20) u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z6328 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z4062,Z7554,Z175⟩,⟨(R Z1036 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1995 35),(R Z5610 u100 100),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2817,Z6803,Z2817,Z2817⟩⟩,⟨⟨Z459,(R Z4254 u20 20),(R (R Z7744 u34 34) u98 98),Z459⟩,⟨Z1278,Z5163,Z1278,Z1278⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨Z3045,(R (R Z7070 u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z572,(R Z4516 u100 100),Z572,Z572⟩,⟨Z1419,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2339 45),Z5988,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨(R Z771 u80 80),Z4922,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R Z6462 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,(R Z7415 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3706,(R (R (R Z7445 u34 34) u80 80) u98 98),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,(R (R Z5498 u63 63) u127 127),Z1627,Z1627⟩,⟨Z2661,(R (R Z6550 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨Z282,(R (R Z4120 u63 63) u127 127),(R Z7639 u88 88),Z282⟩,⟨Z1106,(R Z5075 u20 20),Z1106,Z1106⟩,⟨(R u45 Z2084 45),Z5648,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,Z6870,Z2852,Z2852⟩⟩,⟨⟨Z502,Z4320,Z7806,Z502⟩,⟨Z1337,(R (R Z5198 u20 20) u100 100),Z1337,Z1337⟩,⟨Z2269,(R Z5777 u100 100),Z2269,Z2269⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7131 u34 34) u98 98),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z595,(R Z4576 u100 100),Z595,Z595⟩,⟨(R Z1462 u124 124),(R (R Z5330 u20 20) u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2421 109),(R Z6122 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R Z7299 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7475 u80 80),(R u65 Z67 65)⟩,⟨Z933,Z4986,Z933,Z933⟩,⟨(R u35 Z1825 35),Z5537,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2749,Z6748,Z2749,Z2749⟩⟩,⟨⟨(R Z325 u8 8),(R Z4160 u103 103),(R Z7670 u88 88),(R Z325 u8 8)⟩,⟨(R Z1144 u88 88),Z5116,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2165,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2165,Z2165⟩,⟨(R (R Z2891 u88 88) u128 128),Z6954,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z533,Z4378,Z7843,Z533⟩,⟨Z1369,Z5233,Z1369,Z1369⟩,⟨(R u45 Z2307 45),(R (R Z5816 u63 63) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3209,(R Z7189 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4656,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5367 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6251,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3527,(R Z7339 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,Z7515,(R u65 Z125 65)⟩,⟨Z986,(R Z5014 u100 100),Z986,Z986⟩,⟨(R Z1950 u34 34),(R (R Z5583 u63 63) u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2776,Z6776,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4202,Z7707,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5143,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,(R Z5717 u103 103),Z2212,Z2212⟩,⟨Z2978,Z7013,Z2978,Z2978⟩⟩,⟨⟨Z560,Z4446,Z560,Z560⟩,⟨Z1405,Z5262,Z1405,Z1405⟩,⟨(R u109 Z2326 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z7216,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4732 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,Z7384,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4072,(R Z7571 u88 88),(R u72 Z184 72)⟩,⟨(R Z1040 u88 88),(R (R Z5053 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2031,Z5618,Z2031,Z2031⟩,⟨(R Z2836 u103 103),(R Z6825 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z474,(R Z4262 u20 20),(R (R Z7749 u34 34) u98 98),Z474⟩,⟨(R u93 Z1292 93),Z5172,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2247,(R (R Z5742 u63 63) u127 127),Z2247,Z2247⟩,⟨(R Z3049 u124 124),(R Z7078 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z576,Z4530,Z576,Z576⟩,⟨(R u60 Z1426 60),(R (R Z5297 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),Z6016,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3385,(R (R Z7251 u34 34) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z776,Z4928,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5445,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z6484 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R Z7421 u80 80),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3651,(R (R Z7428 u80 80) u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z784,(R (R Z4936 u63 63) u127 127),Z784,Z784⟩,⟨(R u93 Z1582 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6512,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4084 u100 100),(R (R Z7591 u34 34) u98 98),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R Z5063 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2041,(R Z5630 u103 103),Z2041,Z2041⟩,⟨Z2841,(R (R Z6840 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z488,(R (R Z4276 u20 20) u100 100),(R (R Z7755 u34 34) u98 98),Z488⟩,⟨Z1315,Z5179,Z1315,Z1315⟩,⟨(R u60 Z2252 60),(R Z5754 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),(R (R Z7085 u34 34) u98 98),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z581,Z4540,Z581,Z581⟩,⟨Z1441,(R (R Z5309 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2364 109),Z6050,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3433,Z7272,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R (R (R Z7450 u34 34) u80 80) u98 98),Z35⟩,⟨(R Z906 u20 20),Z4967,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5510,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6560 u34 34) u98 98),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4130,(R (R (R Z7647 u34 34) u88 88) u98 98),(R u72 Z288 72)⟩,⟨Z1116,(R Z5082 u20 20),Z1116,Z1116⟩,⟨(R u109 Z2121 109),Z5657,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2857 64),Z6904,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z508,Z4334,Z7818,Z508⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨(R Z2291 u124 124),(R (R (R Z5788 u63 63) u100 100) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7158,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z606,Z4596,Z606,Z606⟩,⟨(R u29 Z1477 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u64 Z2454 64),Z6154,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3471,(R Z7305 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R (R Z7491 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),Z4997,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1838,(R Z5549 u100 100),Z1838,Z1838⟩,⟨Z2762,Z6759,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z334 72),Z4172,(R Z7676 u88 88),(R u72 Z334 72)⟩,⟨Z1155,Z5125,Z1155,Z1155⟩,⟨Z2181,(R (R Z5701 u63 63) u127 127),Z2181,Z2181⟩,⟨(R u113 Z2928 113),(R Z6975 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4404,Z544,Z544⟩,⟨Z1383,(R (R Z5246 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3279 64),(R Z7195 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z682,(R (R Z4690 u63 63) u127 127),Z682,Z682⟩,⟨(R u93 Z1496 93),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6288,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3542,Z7351,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3879,(R (R Z7525 u34 34) u98 98),(R (R Z162 u8 8) u20 20)⟩,⟨Z1023,(R Z5021 u103 103),Z1023,Z1023⟩,⟨(R Z1972 u98 98),(R Z5598 u100 100),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2783,(R Z6785 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z420 1),Z4232,Z7714,(R u1 Z420 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5152 u100 100),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2225,(R Z5725 u103 103),Z2225,Z2225⟩,⟨(R Z2993 u124 124),Z7039,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4468 u63 63) u127 127),Z565,Z565⟩,⟨Z1410,(R Z5271 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,(R Z7233 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z742,Z4910,Z742,Z742⟩,⟨(R u93 Z1530 93),(R (R (R Z5414 u20 20) u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),Z6428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3578,(R Z7400 u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R (R Z7434 u34 34) u80 80) u98 98),(R u65 Z22 65)⟩,⟨Z793,(R Z4940 u20 20),Z793,Z793⟩,⟨(R Z1604 u127 127),Z5474,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2612 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4100,(R (R Z7595 u34 34) u98 98),Z247⟩,⟨(R u93 Z1083 93),Z5067,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2055 u8 8),Z5636,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z2845 64),(R (R Z6844 u34 34) u98 98),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z495,(R Z4298 u20 20),(R (R Z7761 u34 34) u98 98),Z495⟩,⟨Z1323,(R (R Z5189 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u60 Z2256 60),(R (R Z5762 u100 100) u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7100,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z585,(R (R Z4552 u63 63) u127 127),Z585,Z585⟩,⟨Z1447,(R (R Z5317 u20 20) u100 100),Z1447,Z1447⟩,⟨(R u45 Z2384 45),Z6082,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3452,Z7284,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z7463 u80 80),(R u1 Z40 1)⟩,⟨Z921,(R Z4971 u103 103),Z921,Z921⟩,⟨(R u35 Z1770 35),(R (R Z5520 u63 63) u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2708 113),Z6632,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z4140,(R Z7661 u88 88),Z298⟩,⟨Z1128,Z5098,Z1128,Z1128⟩,⟨Z2136,(R Z5666 u100 100),Z2136,Z2136⟩,⟨Z2867,Z6914,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4352,Z7823,Z512⟩,⟨Z1355,Z5218,Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z5798,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3169 64),(R Z7173 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4620 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5352 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2472,(R (R Z6196 u34 34) u98 98),Z2472,Z2472⟩,⟨Z3495,(R (R Z7310 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3823,Z7499,(R u35 (R u1 Z101 1) 35)⟩,⟨Z969,Z5005,Z969,Z969⟩,⟨(R Z1920 u103 103),(R Z5562 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6766,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4186 u63 63) u127 127),(R (R Z7690 u34 34) u98 98),(R u72 Z380 72)⟩,⟨Z1172,Z5136,Z1172,Z1172⟩,⟨(R Z2186 u98 98),(R Z5708 u100 100),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2946,Z6987,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4428,Z550,Z550⟩,⟨Z1392,Z5254,Z1392,Z1392⟩,⟨(R u109 Z2319 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z694,(R (R Z4706 u63 63) u127 127),Z694,Z694⟩,⟨(R u29 Z1501 29),(R (R Z5380 u20 20) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z6312 u34 34) u80 80) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3547,(R (R Z7357 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4054,Z7546,(R (R Z167 u8 8) u20 20)⟩,⟨Z1030,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1030,Z1030⟩,⟨(R Z1976 u98 98),Z5606,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2787,(R Z6790 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R (R Z7741 u34 34) u98 98),(R u65 Z446 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5157 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2240 u99 99),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2998 u124 124),Z7054,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z569,(R (R Z4510 u63 63) u127 127),Z569,Z569⟩,⟨Z1414,Z5283,Z1414,Z1414⟩,⟨(R u45 Z2336 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3368,Z7240,Z3368,Z3368⟩⟩,⟨⟨Z748,Z4917,Z748,Z748⟩,⟨(R u93 Z1534 93),(R Z5433 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),(R Z6451 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z7408 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R Z7439 u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2628,(R (R Z6546 u34 34) u98 98),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z275 72),Z4108,(R Z7636 u88 88),(R u72 Z275 72)⟩,⟨Z1098,(R (R Z5072 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u72 Z2076 72),(R (R Z5642 u63 63) u127 127),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u64 Z2849 64),Z6863,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z499,Z4314,Z7803,Z499⟩,⟨Z1330,(R Z5195 u20 20),Z1330,Z1330⟩,⟨Z2260,(R Z5772 u100 100),Z2260,Z2260⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7116 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z591,(R Z4564 u100 100),Z591,Z591⟩,⟨Z1456,(R Z5325 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2397 45),Z6106,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,(R (R Z7295 u80 80) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7469 u80 80),(R u65 Z63 65)⟩,⟨Z930,(R Z4981 u100 100),Z930,Z930⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R Z5531 u63 63) u127 127),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2731,Z6692,Z2731,Z2731⟩⟩,⟨⟨Z320,(R Z4150 u100 100),(R Z7665 u88 88),Z320⟩,⟨Z1141,Z5111,Z1141,Z1141⟩,⟨Z2159,(R (R Z5679 u63 63) u127 127),Z2159,Z2159⟩,⟨(R Z2887 u128 128),(R (R (R Z6936 u34 34) u80 80) u98 98),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z522,Z4364,Z7837,Z522⟩,⟨Z1359,Z5223,Z1359,Z1359⟩,⟨(R u45 Z2302 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3206 u128 128),Z7183,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6242,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3503,(R Z7332 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7506 u88 88),(R u65 Z115 65)⟩,⟨Z979,Z5010,Z979,Z979⟩,⟨(R Z1946 u34 34),(R (R Z5571 u63 63) u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2773,Z6772,Z2773,Z2773⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4194,(R (R Z7694 u34 34) u98 98),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R Z5140 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u35 Z2197 35),(R Z5713 u100 100),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u60 Z2961 60),(R (R Z6997 u34 34) u98 98),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z556,Z4436,Z556,Z556⟩,⟨Z1396,Z5259,Z1396,Z1396⟩,⟨(R u109 Z2323 109),Z5845,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7208,Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4718 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R Z6330 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,Z7379,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4064,Z7558,(R u72 Z178 72)⟩,⟨(R Z1037 u88 88),Z5042,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1996 35),(R Z5612 u100 100),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2820,(R (R Z6808 u34 34) u98 98),Z2820,Z2820⟩⟩,⟨⟨Z465,(R Z4256 u20 20),(R (R Z7745 u34 34) u98 98),Z465⟩,⟨(R u93 Z1281 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,(R (R Z5737 u63 63) u127 127),Z2244,Z2244⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7071 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4520,Z573,Z573⟩,⟨(R u60 Z1420 60),Z5292,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2356 109),(R (R Z5990 u34 34) u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3378,Z7245,Z3378,Z3378⟩⟩,⟨⟨(R Z772 u80 80),Z4923,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R Z6478 u88 88),Z2575,Z2575⟩,⟨Z3596,(R Z7416 u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R (R (R Z7446 u34 34) u80 80) u98 98),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4957,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5502 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2667,(R (R Z6552 u34 34) u98 98),Z2667,Z2667⟩⟩,⟨⟨(R u72 Z284 72),Z4122,(R Z7641 u88 88),(R u72 Z284 72)⟩,⟨Z1107,(R Z5076 u20 20),Z1107,Z1107⟩,⟨(R Z2107 u33 33),(R (R Z5649 u63 63) u127 127),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2853,Z6875,Z2853,Z2853⟩⟩,⟨⟨Z503,Z4322,Z7809,Z503⟩,⟨Z1342,(R (R Z5200 u20 20) u103 103),Z1342,Z1342⟩,⟨Z2272,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2272,Z2272⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7132 u34 34) u98 98),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z599,(R Z4584 u100 100),Z599,Z599⟩,⟨(R Z1463 u124 124),(R (R Z5332 u20 20) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6130 u34 34) u98 98),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3464,(R Z7300 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7476 u80 80),(R u65 Z69 65)⟩,⟨Z934,(R (R Z4990 u63 63) u127 127),Z934,Z934⟩,⟨(R u35 Z1826 35),Z5538,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2750,(R Z6749 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z328 72),Z4162,(R Z7671 u88 88),(R u72 Z328 72)⟩,⟨(R Z1145 u88 88),(R Z5117 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2166,Z5688,Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u128 128),Z6956,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z539,Z4380,Z539,Z539⟩,⟨Z1370,(R (R Z5234 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u45 Z2308 45),(R Z5818 u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7190 u80 80) u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4666,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5368 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6252,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3528,(R Z7341 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7516,(R u65 Z126 65)⟩,⟨Z988,(R Z5016 u100 100),Z988,Z988⟩,⟨Z1954,(R (R Z5586 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2778,(R Z6779 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4210,Z7708,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1203,Z5144,Z1203,Z1203⟩,⟨Z2218,Z5718,Z2218,Z2218⟩,⟨Z2979,Z7016,Z2979,Z2979⟩⟩,⟨⟨Z561,Z4450,Z561,Z561⟩,⟨Z1406,Z5263,Z1406,Z1406⟩,⟨(R u109 Z2328 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z7224,Z3335,Z3335⟩⟩,⟨⟨Z722,Z4904,Z722,Z722⟩,⟨(R u29 Z1510 29),(R Z5404 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,(R Z6402 u88 88),Z2522,Z2522⟩,⟨Z3570,Z7386,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4074,(R Z7576 u88 88),(R Z191 u100 100)⟩,⟨(R Z1041 u88 88),(R (R Z5056 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2032,Z5621,Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6826 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z475,(R Z4266 u20 20),(R (R Z7750 u34 34) u98 98),Z475⟩,⟨(R u93 Z1293 93),Z5173,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2248 60),(R (R Z5746 u63 63) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7080 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4532,Z577,Z577⟩,⟨(R u60 Z1429 60),Z5298,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2360 109),Z6020,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3388,(R (R Z7252 u34 34) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z778,(R Z4929 u103 103),Z778,Z778⟩,⟨(R u29 Z1565 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z6487 u88 88),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3620,(R (R Z7423 u80 80) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30716 ok30716)
